#include <algorithm>
#include <chrono>
#include <cstdint>
#include <deque>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <sys/resource.h>
#include <utility>
#include <vector>

#include <flint/arb.h>
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <gmp.h>
#include <mpfr.h>
#include <primesieve.hpp>

namespace {

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using i128 = __int128_t;
namespace fs = std::filesystem;

constexpr u64 kAuditOrigin = 2;
constexpr u64 kAuditBlockWidth = u64{1} << 24;
constexpr u64 kGeneratorChunkWidth = u64{1} << 27;
constexpr u128 kQ = u128{1} << 64;
constexpr u128 kSignedI128Max = (u128{1} << 127) - 1;
constexpr u128 kSignedI128MinMagnitude = u128{1} << 127;
constexpr u64 kTargetLastLowerMember = 349018493647ULL;
constexpr u64 kTargetEnd = 349018493648ULL;
constexpr std::size_t kExpectedBlockCount = 20804;
constexpr std::size_t kExpectedChunkCount = 2601;
constexpr u64 kExpectedFinalAuditSpan = 2069198;
constexpr u64 kExpectedFinalGeneratorSpan = 52400846;
constexpr u64 kRssStopCapBytes = 536870912;
constexpr double kChunkTimeoutSeconds = 300.0;

constexpr const char* kCertificatePath =
    "audit/computational/data/C6_CERTIFICATE.json";
constexpr const char* kParameterPath =
    "audit/computational/execution_parameters.json";
constexpr const char* kToolVersionsPath =
    "audit/computational/TOOL_VERSIONS.json";
constexpr const char* kSourcePath =
    "audit/computational/src/enumerate_gap6.cpp";
constexpr const char* kCheckpointRoot = ".build/audit-002/e2-checkpoints";
constexpr const char* kOutputDirectory =
    "audit/computational/data/enumeration";

constexpr const char* kDependencyIdentity =
    "primesieve=12.15@4f85384851da23c36c01ec01ef85b5d9d246e556;"
    "flint=3.6.0@8d5454b96761fafe4d5a9da76a369a602f500f49;"
    "mpfr=4.2.2;gmp=6.3.0";

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

u64 checked_add_u64(u64 left, u64 right) {
    require(right <= std::numeric_limits<u64>::max() - left,
            "uint64 addition overflow");
    return left + right;
}

u128 checked_mul_u128(u128 left, u128 right) {
    if (left != 0) {
        require(right <= static_cast<u128>(-1) / left,
                "uint128 multiplication overflow");
    }
    return left * right;
}

std::string u128_to_decimal(u128 value) {
    if (value == 0) {
        return "0";
    }
    std::string result;
    while (value != 0) {
        const unsigned digit = static_cast<unsigned>(value % 10);
        result.push_back(static_cast<char>('0' + digit));
        value /= 10;
    }
    std::reverse(result.begin(), result.end());
    return result;
}

std::string i128_to_decimal(i128 value) {
    if (value >= 0) {
        return u128_to_decimal(static_cast<u128>(value));
    }
    const u128 magnitude = static_cast<u128>(-(value + 1)) + 1;
    return "-" + u128_to_decimal(magnitude);
}

u128 parse_u128(const std::string& text, const std::string& label) {
    require(!text.empty(), label + " is empty");
    require(text == "0" || text.front() != '0',
            label + " has a noncanonical leading zero");
    u128 value = 0;
    for (const char digit : text) {
        require(digit >= '0' && digit <= '9',
                label + " is not an unsigned decimal integer");
        const u128 next = checked_mul_u128(value, 10);
        require(next <= static_cast<u128>(-1) -
                             static_cast<unsigned>(digit - '0'),
                label + " exceeds uint128");
        value = next + static_cast<unsigned>(digit - '0');
    }
    return value;
}

u64 parse_u64(const std::string& text, const std::string& label) {
    const u128 value = parse_u128(text, label);
    require(value <= std::numeric_limits<u64>::max(),
            label + " exceeds uint64");
    return static_cast<u64>(value);
}

i128 parse_i128(const std::string& text, const std::string& label) {
    require(!text.empty(), label + " is empty");
    if (text.front() != '-') {
        const u128 value = parse_u128(text, label);
        require(value <= kSignedI128Max, label + " exceeds signed int128");
        return static_cast<i128>(value);
    }
    const std::string magnitude_text = text.substr(1);
    const u128 magnitude = parse_u128(magnitude_text, label + " magnitude");
    require(magnitude < kSignedI128MinMagnitude,
            label + " exceeds signed int128");
    return -static_cast<i128>(magnitude);
}

struct ArbValue {
    arb_t value;
    ArbValue() { arb_init(value); }
    ~ArbValue() { arb_clear(value); }
    ArbValue(const ArbValue&) = delete;
    ArbValue& operator=(const ArbValue&) = delete;
};

struct FmpzValue {
    fmpz_t value;
    FmpzValue() { fmpz_init(value); }
    ~FmpzValue() { fmpz_clear(value); }
    FmpzValue(const FmpzValue&) = delete;
    FmpzValue& operator=(const FmpzValue&) = delete;
};

std::string fmpz_to_decimal(const fmpz_t value) {
    char* raw = fmpz_get_str(nullptr, 10, value);
    require(raw != nullptr, "fmpz_get_str returned null");
    std::string result(raw);
    flint_free(raw);
    return result;
}

void set_fmpz_decimal(fmpz_t target, const std::string& text,
                      const std::string& label) {
    require(fmpz_set_str(target, text.c_str(), 10) == 0,
            label + " is not an FLINT decimal integer");
}

u64 fnv1a64(std::string_view text) {
    u64 hash = 1469598103934665603ULL;
    for (const unsigned char byte : text) {
        hash ^= byte;
        hash *= 1099511628211ULL;
    }
    return hash;
}

std::string read_file(const fs::path& path) {
    std::ifstream input(path, std::ios::binary);
    require(input.good(), "cannot open input file: " + path.string());
    std::ostringstream buffer;
    buffer << input.rdbuf();
    require(input.good() || input.eof(),
            "failed while reading input file: " + path.string());
    return buffer.str();
}

std::string regex_escape(const std::string& text) {
    std::string result;
    for (const char c : text) {
        if (std::string("\\.^$|()[]{}*+?").find(c) != std::string::npos) {
            result.push_back('\\');
        }
        result.push_back(c);
    }
    return result;
}

std::string json_string_field(const std::string& text,
                              const std::string& key) {
    const std::regex expression("\\\"" + regex_escape(key) +
                                "\\\"\\s*:\\s*\\\"([^\\\"]*)\\\"");
    std::smatch match;
    require(std::regex_search(text, match, expression),
            "missing JSON string field: " + key);
    return match[1].str();
}

std::string json_scalar_field(const std::string& text,
                              const std::string& key) {
    const std::string escaped = regex_escape(key);
    const std::regex quoted("\\\"" + escaped +
                            "\\\"\\s*:\\s*\\\"(-?[0-9]+)\\\"");
    std::smatch match;
    if (std::regex_search(text, match, quoted)) {
        return match[1].str();
    }
    const std::regex numeric("\\\"" + escaped +
                             "\\\"\\s*:\\s*(-?[0-9]+)");
    require(std::regex_search(text, match, numeric),
            "missing JSON integer field: " + key);
    return match[1].str();
}

bool json_boolean_field(const std::string& text, const std::string& key) {
    const std::regex expression("\\\"" + regex_escape(key) +
                                "\\\"\\s*:\\s*(true|false)");
    std::smatch match;
    require(std::regex_search(text, match, expression),
            "missing JSON boolean field: " + key);
    return match[1].str() == "true";
}

struct C6Input {
    std::string lower_numerator;
    slong lower_exponent = 0;
    std::string upper_numerator;
    slong upper_exponent = 0;
    slong precision_bits = 0;
};

slong parse_slong(const std::string& text, const std::string& label) {
    std::size_t consumed = 0;
    long long value = 0;
    try {
        value = std::stoll(text, &consumed, 10);
    } catch (const std::exception&) {
        throw std::runtime_error(label + " is not a signed decimal integer");
    }
    require(consumed == text.size(), label + " has trailing characters");
    require(value >= std::numeric_limits<slong>::min() &&
                value <= std::numeric_limits<slong>::max(),
            label + " exceeds slong");
    return static_cast<slong>(value);
}

int compare_dyadic(const std::string& left_numerator, slong left_exponent,
                   const std::string& right_numerator,
                   slong right_exponent) {
    FmpzValue left;
    FmpzValue right;
    set_fmpz_decimal(left.value, left_numerator, "left dyadic numerator");
    set_fmpz_decimal(right.value, right_numerator, "right dyadic numerator");
    if (left_exponent == right_exponent) {
        return fmpz_cmp(left.value, right.value);
    }
    FmpzValue scaled;
    if (left_exponent > right_exponent) {
        const slong shift = left_exponent - right_exponent;
        require(shift >= 0,
                "negative dyadic comparison shift");
        fmpz_mul_2exp(scaled.value, left.value,
                      static_cast<ulong>(shift));
        return fmpz_cmp(scaled.value, right.value);
    }
    const slong shift = right_exponent - left_exponent;
    require(shift >= 0,
            "negative dyadic comparison shift");
    fmpz_mul_2exp(scaled.value, right.value,
                  static_cast<ulong>(shift));
    return fmpz_cmp(left.value, scaled.value);
}

C6Input read_c6_certificate(const fs::path& path) {
    const std::string text = read_file(path);
    require(json_string_field(text, "schema") ==
                "audit-002-e1-c6-certificate-v1",
            "C6 certificate schema mismatch");
    require(json_string_field(text, "status") == "PASS",
            "C6 certificate is not PASS");
    require(json_string_field(text, "normalization") == "C6 = 4 * Ctp",
            "C6 certificate normalization mismatch");
    require(json_boolean_field(text, "width_le_2^-40"),
            "C6 certificate width flag is not true");

    const std::regex enclosure(
        R"REGEX("C6_enclosure"\s*:\s*\{\s*"lower"\s*:\s*\{\s*"numerator"\s*:\s*"(-?[0-9]+)"\s*,\s*"exponent2"\s*:\s*"(-?[0-9]+)"\s*\}\s*,\s*"upper"\s*:\s*\{\s*"numerator"\s*:\s*"(-?[0-9]+)"\s*,\s*"exponent2"\s*:\s*"(-?[0-9]+)"\s*\})REGEX");
    std::smatch match;
    require(std::regex_search(text, match, enclosure),
            "C6 certificate enclosure is missing or reordered");

    C6Input result;
    result.lower_numerator = match[1].str();
    result.lower_exponent =
        parse_slong(match[2].str(), "C6 lower exponent");
    result.upper_numerator = match[3].str();
    result.upper_exponent =
        parse_slong(match[4].str(), "C6 upper exponent");
    result.precision_bits = parse_slong(
        json_scalar_field(text, "arb_precision_bits"),
        "C6 Arb precision");
    require(result.precision_bits > 0,
            "C6 Arb precision is not positive");
    require(compare_dyadic(result.lower_numerator, result.lower_exponent,
                           result.upper_numerator,
                           result.upper_exponent) <= 0,
            "C6 certificate interval is inverted");
    require(compare_dyadic(result.lower_numerator, result.lower_exponent,
                           "0", 0) > 0,
            "C6 lower endpoint is not positive");
    return result;
}

struct Context {
    std::string source_identity;
    std::string parameter_identity;
    std::string tool_versions_identity;
    std::string c6_identity;
    std::string dependency_identity = kDependencyIdentity;
    C6Input c6;
};

Context load_context() {
    const std::string source_text = read_file(kSourcePath);
    const std::string parameter_text = read_file(kParameterPath);
    const std::string tool_text = read_file(kToolVersionsPath);
    const std::string certificate_text = read_file(kCertificatePath);

    require(json_string_field(parameter_text, "stage") == "Audit 002 E0",
            "execution parameter stage mismatch");
    require(json_string_field(parameter_text, "status") == "PASS",
            "execution parameters are not PASS");
    require(json_scalar_field(parameter_text, "audit_origin") == "2",
            "execution audit origin mismatch");
    require(json_scalar_field(parameter_text, "audit_block_width") ==
                "16777216",
            "execution audit block width mismatch");
    require(json_scalar_field(parameter_text, "generator_chunk_width") ==
                "134217728",
            "execution generator chunk width mismatch");
    require(json_scalar_field(parameter_text, "Q") ==
                "18446744073709551616",
            "execution Q mismatch");
    require(json_scalar_field(parameter_text, "processes") == "1",
            "execution process count mismatch");
    require(json_scalar_field(parameter_text, "primesieve_threads") == "1",
            "execution primesieve thread count mismatch");
    require(json_scalar_field(parameter_text, "target_scale_upper_bound") ==
                "349018493647",
            "execution target identity mismatch");

    require(std::string(primesieve::primesieve_version()) == "12.15",
            "installed primesieve version mismatch");
    require(std::string(flint_version) == "3.6.0",
            "installed FLINT version mismatch");
    require(std::string(mpfr_get_version()) == "4.2.2",
            "installed MPFR version mismatch");
    require(std::string(gmp_version) == "6.3.0",
            "installed GMP version mismatch");

    Context result;
    result.source_identity = u128_to_decimal(fnv1a64(source_text));
    result.parameter_identity = u128_to_decimal(fnv1a64(parameter_text));
    result.tool_versions_identity = u128_to_decimal(fnv1a64(tool_text));
    result.c6_identity = u128_to_decimal(fnv1a64(certificate_text));
    result.c6 = read_c6_certificate(kCertificatePath);
    return result;
}

u128 floor_q_times_dyadic(const fmpz_t numerator, slong exponent) {
    FmpzValue scaled;
    fmpz_mul_2exp(scaled.value, numerator, 64);
    if (exponent >= 0) {
        fmpz_mul_2exp(scaled.value, scaled.value,
                      static_cast<ulong>(exponent));
    } else {
        const slong shift = -exponent;
        require(shift >= 0,
                "negative dyadic floor shift");
        fmpz_fdiv_q_2exp(scaled.value, scaled.value,
                         static_cast<ulong>(shift));
    }
    require(fmpz_cmp_ui(scaled.value, 0) >= 0,
            "dyadic floor is negative");
    return parse_u128(fmpz_to_decimal(scaled.value),
                      "floored slope numerator");
}

u128 make_slope_numerator(u64 b, const C6Input& c6) {
    FmpzValue c6_numerator;
    set_fmpz_decimal(c6_numerator.value, c6.lower_numerator,
                     "C6 lower endpoint numerator");
    FmpzValue c6_exponent;
    fmpz_set_si(c6_exponent.value, c6.lower_exponent);

    ArbValue c6_lower;
    arb_set_fmpz_2exp(c6_lower.value, c6_numerator.value,
                      c6_exponent.value);
    require(arb_is_positive(c6_lower.value),
            "exact C6 lower endpoint is not positive");

    ArbValue exact_b;
    require(b <= std::numeric_limits<ulong>::max(),
            "block endpoint does not fit Arb input type");
    arb_set_ui(exact_b.value, static_cast<ulong>(b));

    ArbValue log_b;
    arb_log(log_b.value, exact_b.value, c6.precision_bits);
    require(arb_is_finite(log_b.value) && arb_is_positive(log_b.value),
            "rigorous log(b) interval is not finite and positive");

    ArbValue log_square;
    arb_mul(log_square.value, log_b.value, log_b.value,
            c6.precision_bits);
    require(arb_is_positive(log_square.value),
            "rigorous log(b)^2 interval is not positive");

    ArbValue derivative_lower;
    arb_div(derivative_lower.value, c6_lower.value, log_square.value,
            c6.precision_bits);
    require(arb_is_finite(derivative_lower.value) &&
                arb_is_positive(derivative_lower.value),
            "rigorous derivative lower interval is not positive");

    FmpzValue lower_endpoint;
    FmpzValue upper_endpoint;
    FmpzValue endpoint_exponent;
    arb_get_interval_fmpz_2exp(lower_endpoint.value, upper_endpoint.value,
                               endpoint_exponent.value,
                               derivative_lower.value);
    require(fmpz_cmp(lower_endpoint.value, upper_endpoint.value) <= 0,
            "rigorous derivative interval is inverted");
    require(fmpz_cmp_ui(lower_endpoint.value, 0) > 0,
            "rigorous derivative lower endpoint is not positive");

    const slong exponent = parse_slong(fmpz_to_decimal(endpoint_exponent.value),
                                       "derivative endpoint exponent");
    const u128 result = floor_q_times_dyadic(lower_endpoint.value, exponent);
    require(result > 0, "slope numerator is zero");
    require(result < kQ * 16,
            "slope numerator exceeds signed-envelope design bound");
    return result;
}

struct BlockSpec {
    std::size_t id = 0;
    u64 a = 0;
    u64 b = 0;
    u128 slope_num = 0;
};

std::size_t block_index_for(u64 value, u64 width = kAuditBlockWidth) {
    require(value >= kAuditOrigin, "value precedes audit origin");
    require(width > 0, "block width is zero");
    const u128 index = (static_cast<u128>(value) - kAuditOrigin) /
                       width;
    require(index <= std::numeric_limits<std::size_t>::max(),
            "block index exceeds size_t");
    return static_cast<std::size_t>(index);
}

std::vector<BlockSpec> make_blocks(const C6Input& c6, u64 lower,
                                   u64 upper, u64 width) {
    require(lower < upper, "block domain is empty");
    require(lower == kAuditOrigin, "block origin mismatch");
    require(width == kAuditBlockWidth, "unexpected block width");
    std::vector<BlockSpec> result;
    for (u64 a = lower; a < upper;) {
        const u64 nominal_b = checked_add_u64(a, width);
        const u64 b = std::min(nominal_b, upper);
        BlockSpec block;
        block.id = result.size();
        block.a = a;
        block.b = b;
        block.slope_num = make_slope_numerator(b, c6);
        result.push_back(block);
        a = b;
    }
    require(result.size() == kExpectedBlockCount,
            "frozen block count mismatch");
    require(result.front().a == kAuditOrigin &&
                result.back().b == kTargetEnd,
            "frozen block domain mismatch");
    require(result.back().b - result.back().a == kExpectedFinalAuditSpan,
            "frozen final block span mismatch");
    for (std::size_t i = 0; i < result.size(); ++i) {
        require(result[i].id == i, "block ids are not stable");
        require(result[i].a < result[i].b, "empty block in frozen layout");
        if (i + 1 < result.size()) {
            require(result[i].b == result[i + 1].a,
                    "block layout has a gap or overlap");
            require(result[i].b - result[i].a == kAuditBlockWidth,
                    "non-final block is not complete width");
        }
        require(result[i].slope_num > 0,
                "precomputed block slope is not positive");
    }
    return result;
}

struct ChunkSpec {
    std::size_t id = 0;
    u64 L = 0;
    u64 R = 0;
    u64 prime_generation_stop = 0;
    u64 audit_block_width = kAuditBlockWidth;
    std::size_t audit_block_first = 0;
    std::size_t audit_block_last = 0;
};

std::vector<ChunkSpec> make_chunks(const std::vector<BlockSpec>& blocks,
                                   u64 lower, u64 upper, u64 width) {
    require(width == kGeneratorChunkWidth, "unexpected generator width");
    std::vector<ChunkSpec> result;
    for (u64 L = lower; L < upper;) {
        const u64 nominal_R = checked_add_u64(L, width);
        const u64 R = std::min(nominal_R, upper);
        const std::size_t first = block_index_for(L);
        const std::size_t last = block_index_for(R - 1);
        require(first < blocks.size() && last < blocks.size() && first <= last,
                "chunk block index is outside frozen layout");
        require(blocks[first].a == L && blocks[last].b == R,
                "chunk boundary is not a block boundary");
        ChunkSpec chunk;
        chunk.id = result.size();
        chunk.L = L;
        chunk.R = R;
        chunk.prime_generation_stop = checked_add_u64(R, 5);
        chunk.audit_block_width = kAuditBlockWidth;
        chunk.audit_block_first = first;
        chunk.audit_block_last = last;
        result.push_back(chunk);
        L = R;
    }
    require(result.size() == kExpectedChunkCount,
            "frozen generator chunk count mismatch");
    require(result.front().L == kAuditOrigin &&
                result.back().R == kTargetEnd,
            "frozen chunk domain mismatch");
    require(result.back().R - result.back().L == kExpectedFinalGeneratorSpan,
            "frozen final generator span mismatch");
    for (std::size_t i = 0; i < result.size(); ++i) {
        require(result[i].id == i, "chunk ids are not stable");
        require(result[i].L < result[i].R,
                "empty chunk in frozen layout");
        if (i + 1 < result.size()) {
            require(result[i].R == result[i + 1].L,
                    "chunk layout has a gap or overlap");
            require(result[i].R - result[i].L == kGeneratorChunkWidth,
                    "non-final chunk is not complete width");
        }
    }
    return result;
}

struct BlockRecord {
    BlockSpec spec;
    u64 pair_count = 0;
    std::optional<u64> first_pair;
    std::optional<u64> second_last_pair;
    std::optional<u64> last_pair;
    std::optional<i128> envelope_max;
    std::optional<u64> argmax_p;
};

struct ChunkResult {
    ChunkSpec spec;
    u64 generated_prime_count = 0;
    u64 pair_count = 0;
    std::optional<u64> first_pair;
    std::optional<u64> second_last_pair;
    std::optional<u64> last_pair;
    std::vector<BlockRecord> blocks;
    std::string checkpoint_hash;
};

i128 checked_envelope(u64 ordinal, u128 slope_numerator, u64 distance) {
    const u128 left = checked_mul_u128(kQ, static_cast<u128>(ordinal));
    const u128 right = checked_mul_u128(slope_numerator,
                                        static_cast<u128>(distance));
    require(left <= kSignedI128Max && right <= kSignedI128Max,
            "envelope intermediate exceeds signed int128");
    if (left >= right) {
        return static_cast<i128>(left - right);
    }
    const u128 magnitude = right - left;
    require(magnitude < kSignedI128MinMagnitude,
            "negative envelope exceeds signed int128");
    return -static_cast<i128>(magnitude);
}

class ChunkAccumulator {
  public:
    ChunkAccumulator(const ChunkSpec& chunk,
                     const std::vector<BlockSpec>& block_specs)
        : chunk_(chunk) {
        require(chunk.audit_block_first <= chunk.audit_block_last,
                "chunk has no audit blocks");
        for (std::size_t i = chunk.audit_block_first;
             i <= chunk.audit_block_last; ++i) {
            BlockRecord block;
            block.spec = block_specs[i];
            blocks_.push_back(block);
        }
    }

    void add(u64 lower_member) {
        require(lower_member >= chunk_.L && lower_member < chunk_.R,
                "reducer emitted an unowned lower member");
        if (last_pair_) {
            require(lower_member > *last_pair_,
                    "reducer events are not strictly ordered");
            second_last_pair_ = last_pair_;
        }
        last_pair_ = lower_member;
        if (!first_pair_) {
            first_pair_ = lower_member;
        }
        require(pair_count_ != std::numeric_limits<u64>::max(),
                "chunk pair count overflows uint64");
        ++pair_count_;

        const std::size_t global_block =
            block_index_for(lower_member, chunk_.audit_block_width);
        require(global_block >= chunk_.audit_block_first &&
                    global_block <= chunk_.audit_block_last,
                "event maps outside the owned chunk blocks");
        BlockRecord& block = blocks_[global_block - chunk_.audit_block_first];
        require(lower_member >= block.spec.a && lower_member < block.spec.b,
                "event maps outside its half-open audit block");
        if (block.last_pair) {
            block.second_last_pair = block.last_pair;
        }
        if (!block.first_pair) {
            block.first_pair = lower_member;
        }
        block.last_pair = lower_member;
        require(block.pair_count != std::numeric_limits<u64>::max(),
                "block pair count overflows uint64");
        ++block.pair_count;
        const i128 envelope = checked_envelope(
            block.pair_count, block.spec.slope_num,
            lower_member - block.spec.a);
        if (!block.envelope_max || envelope > *block.envelope_max) {
            block.envelope_max = envelope;
            block.argmax_p = lower_member;
        }
    }

    ChunkResult finish(u64 generated_prime_count) && {
        ChunkResult result;
        result.spec = chunk_;
        result.generated_prime_count = generated_prime_count;
        result.pair_count = pair_count_;
        result.first_pair = first_pair_;
        result.second_last_pair = second_last_pair_;
        result.last_pair = last_pair_;
        result.blocks = std::move(blocks_);
        return result;
    }

  private:
    ChunkSpec chunk_;
    u64 pair_count_ = 0;
    std::optional<u64> first_pair_;
    std::optional<u64> second_last_pair_;
    std::optional<u64> last_pair_;
    std::vector<BlockRecord> blocks_;
};

void validate_generated_primes(const std::vector<u64>& generated,
                               const ChunkSpec& chunk) {
    u64 previous = 0;
    bool have_previous = false;
    for (const u64 prime : generated) {
        require(prime >= chunk.L && prime <= chunk.prime_generation_stop,
                "generated prime lies outside the extended chunk");
        if (have_previous) {
            require(prime > previous,
                    "generated prime sequence is not strictly increasing");
        }
        previous = prime;
        have_previous = true;
    }
}

ChunkResult reduce_a(const std::vector<u64>& generated, const ChunkSpec& chunk,
                     const std::vector<BlockSpec>& block_specs) {
    ChunkAccumulator accumulator(chunk, block_specs);
    std::size_t lower_index = 0;
    while (lower_index < generated.size() && generated[lower_index] < chunk.L) {
        ++lower_index;
    }
    std::size_t upper_index = lower_index;
    while (lower_index < generated.size() &&
           generated[lower_index] < chunk.R) {
        if (upper_index <= lower_index) {
            upper_index = lower_index + 1;
        }
        const u64 target = checked_add_u64(generated[lower_index], 6);
        while (upper_index < generated.size() &&
               generated[upper_index] < target) {
            ++upper_index;
        }
        if (upper_index < generated.size() &&
            generated[upper_index] == target) {
            accumulator.add(generated[lower_index]);
        }
        ++lower_index;
    }
    return std::move(accumulator).finish(
        static_cast<u64>(generated.size()));
}

ChunkResult reduce_b(const std::vector<u64>& generated, const ChunkSpec& chunk,
                     const std::vector<BlockSpec>& block_specs) {
    ChunkAccumulator accumulator(chunk, block_specs);
    std::deque<u64> rolling_predecessors;
    for (const u64 current : generated) {
        while (!rolling_predecessors.empty() &&
               checked_add_u64(rolling_predecessors.front(), 6) < current) {
            rolling_predecessors.pop_front();
        }
        if (!rolling_predecessors.empty() &&
            checked_add_u64(rolling_predecessors.front(), 6) == current) {
            const u64 candidate = rolling_predecessors.front();
            if (candidate >= chunk.L && candidate < chunk.R) {
                accumulator.add(candidate);
            }
        }
        rolling_predecessors.push_back(current);
    }
    return std::move(accumulator).finish(
        static_cast<u64>(generated.size()));
}

void compare_optional(const std::optional<u64>& left,
                      const std::optional<u64>& right,
                      const std::string& label) {
    require(left == right, "A/B mismatch in " + label);
}

void compare_results(const ChunkResult& left, const ChunkResult& right,
                     const std::string& label) {
    require(left.spec.id == right.spec.id && left.spec.L == right.spec.L &&
                left.spec.R == right.spec.R,
            label + ": chunk range");
    require(left.generated_prime_count == right.generated_prime_count,
            label + ": generated prime count");
    require(left.pair_count == right.pair_count,
            label + ": pair count");
    compare_optional(left.first_pair, right.first_pair,
                     label + ": first event");
    compare_optional(left.second_last_pair, right.second_last_pair,
                     label + ": second-last event");
    compare_optional(left.last_pair, right.last_pair,
                     label + ": last event");
    require(left.blocks.size() == right.blocks.size(),
            label + ": block count");
    for (std::size_t i = 0; i < left.blocks.size(); ++i) {
        const BlockRecord& a = left.blocks[i];
        const BlockRecord& b = right.blocks[i];
        require(a.spec.id == b.spec.id && a.spec.a == b.spec.a &&
                    a.spec.b == b.spec.b && a.spec.slope_num == b.spec.slope_num,
                label + ": block identity");
        require(a.pair_count == b.pair_count,
                label + ": per-block count");
        compare_optional(a.first_pair, b.first_pair,
                         label + ": per-block first event");
        compare_optional(a.second_last_pair, b.second_last_pair,
                         label + ": per-block second-last event");
        compare_optional(a.last_pair, b.last_pair,
                         label + ": per-block last event");
        require(a.envelope_max == b.envelope_max,
                label + ": per-block envelope maximum");
        compare_optional(a.argmax_p, b.argmax_p,
                         label + ": per-block argmax");
    }
}

struct LastTwo {
    std::optional<u64> previous;
    std::optional<u64> last;
};

void push_last_two(LastTwo& state, u64 value) {
    state.previous = state.last;
    state.last = value;
}

LastTwo summarize_records(const std::vector<BlockRecord>& blocks) {
    LastTwo result;
    for (const BlockRecord& block : blocks) {
        if (block.pair_count == 0) {
            continue;
        }
        require(block.first_pair && block.last_pair && block.envelope_max &&
                    block.argmax_p,
                "nonempty block has incomplete event summary");
        if (block.pair_count == 1) {
            push_last_two(result, *block.first_pair);
        } else {
            require(static_cast<bool>(block.second_last_pair),
                    "multi-event block has no second-last event");
            push_last_two(result, *block.second_last_pair);
            push_last_two(result, *block.last_pair);
        }
    }
    return result;
}

void validate_chunk_result(const ChunkResult& result,
                           const ChunkSpec& expected,
                           const std::vector<BlockSpec>& block_specs) {
    require(result.spec.id == expected.id && result.spec.L == expected.L &&
                result.spec.R == expected.R &&
                result.spec.prime_generation_stop ==
                    expected.prime_generation_stop &&
                result.spec.audit_block_first == expected.audit_block_first &&
                result.spec.audit_block_last == expected.audit_block_last,
            "chunk result identity mismatch");
    require(result.spec.R - result.spec.L > 0,
            "chunk result has empty ownership range");
    require(result.blocks.size() ==
                expected.audit_block_last - expected.audit_block_first + 1,
            "chunk result block count mismatch");

    u64 block_count_sum = 0;
    std::optional<u64> derived_first;
    std::optional<u64> derived_last;
    for (std::size_t i = 0; i < result.blocks.size(); ++i) {
        const BlockRecord& block = result.blocks[i];
        const BlockSpec& expected_block =
            block_specs[expected.audit_block_first + i];
        require(block.spec.id == expected_block.id &&
                    block.spec.a == expected_block.a &&
                    block.spec.b == expected_block.b &&
                    block.spec.slope_num == expected_block.slope_num,
                "block result identity mismatch");
        require(block.spec.slope_num > 0 &&
                    block.spec.slope_num < kQ * 16,
                "block slope is outside the checked range");
        require(block_count_sum <=
                    std::numeric_limits<u64>::max() - block.pair_count,
                "block count sum overflows uint64");
        block_count_sum += block.pair_count;
        const bool empty = block.pair_count == 0;
        require(static_cast<bool>(block.first_pair) != empty,
                "block first-event nullability mismatch");
        require(static_cast<bool>(block.last_pair) != empty,
                "block last-event nullability mismatch");
        require(static_cast<bool>(block.envelope_max) != empty,
                "block envelope nullability mismatch");
        require(static_cast<bool>(block.argmax_p) != empty,
                "block argmax nullability mismatch");
        require(static_cast<bool>(block.second_last_pair) ==
                    (block.pair_count >= 2),
                "block second-last nullability mismatch");
        if (!empty) {
            require(*block.first_pair >= block.spec.a &&
                        *block.first_pair < block.spec.b &&
                        *block.last_pair >= block.spec.a &&
                        *block.last_pair < block.spec.b &&
                        *block.argmax_p >= block.spec.a &&
                        *block.argmax_p < block.spec.b,
                    "block event lies outside its half-open range");
            require(*block.first_pair <= *block.last_pair,
                    "block first event follows last event");
            if (block.second_last_pair) {
                require(*block.second_last_pair >= block.spec.a &&
                            *block.second_last_pair < block.spec.b &&
                            *block.second_last_pair <= *block.last_pair,
                        "block second-last event lies outside its range");
            }
            if (!derived_first) {
                derived_first = block.first_pair;
            }
            derived_last = block.last_pair;
        }
    }
    require(block_count_sum == result.pair_count,
            "chunk count does not equal block count sum");
    require(result.first_pair == derived_first,
            "chunk first event disagrees with block summaries");
    require(result.last_pair == derived_last,
            "chunk last event disagrees with block summaries");
    const LastTwo derived_last_two = summarize_records(result.blocks);
    require(result.second_last_pair == derived_last_two.previous,
            "chunk second-last event disagrees with block summaries");
    require(result.last_pair == derived_last_two.last,
            "chunk last event disagrees with block summaries");
}

std::string optional_u64(const std::optional<u64>& value) {
    return value ? std::to_string(*value) : std::string();
}

std::string optional_i128(const std::optional<i128>& value) {
    return value ? i128_to_decimal(*value) : std::string();
}

std::vector<std::string> split_csv_fields(const std::string& text) {
    std::vector<std::string> result;
    std::size_t start = 0;
    for (;;) {
        const std::size_t comma = text.find(',', start);
        if (comma == std::string::npos) {
            result.push_back(text.substr(start));
            return result;
        }
        result.push_back(text.substr(start, comma - start));
        start = comma + 1;
    }
}

std::string required_field(const std::map<std::string, std::string>& fields,
                           const std::string& key) {
    const auto found = fields.find(key);
    require(found != fields.end(), "checkpoint missing field: " + key);
    return found->second;
}

std::optional<u64> parse_optional_u64(const std::string& text,
                                      const std::string& label) {
    if (text.empty()) {
        return std::nullopt;
    }
    return parse_u64(text, label);
}

std::optional<i128> parse_optional_i128(const std::string& text,
                                        const std::string& label) {
    if (text.empty()) {
        return std::nullopt;
    }
    return parse_i128(text, label);
}

BlockRecord parse_checkpoint_block(const std::string& line) {
    const std::vector<std::string> fields =
        split_csv_fields(line.substr(std::string("block=").size()));
    require(fields.size() == 10,
            "checkpoint block row has the wrong field count");
    BlockRecord result;
    result.spec.id = static_cast<std::size_t>(
        parse_u64(fields[0], "checkpoint block id"));
    result.spec.a = parse_u64(fields[1], "checkpoint block a");
    result.spec.b = parse_u64(fields[2], "checkpoint block b");
    result.pair_count = parse_u64(fields[3], "checkpoint block pair count");
    result.first_pair = parse_optional_u64(fields[4],
                                           "checkpoint block first event");
    result.last_pair = parse_optional_u64(fields[5],
                                          "checkpoint block last event");
    result.second_last_pair = parse_optional_u64(
        fields[6], "checkpoint block second-last event");
    result.spec.slope_num = parse_u128(fields[7],
                                       "checkpoint block slope numerator");
    result.envelope_max = parse_optional_i128(
        fields[8], "checkpoint block envelope maximum");
    result.argmax_p = parse_optional_u64(fields[9],
                                         "checkpoint block argmax");
    return result;
}

ChunkResult read_checkpoint(const fs::path& path, const ChunkSpec& expected,
                            const std::vector<BlockSpec>& block_specs,
                            const Context& context) {
    const std::string full = read_file(path);
    const std::size_t hash_position = full.rfind("payload_fnv1a64=");
    require(hash_position != std::string::npos,
            "checkpoint has no payload hash");
    const std::string payload = full.substr(0, hash_position);
    const std::string hash_tail = full.substr(hash_position);
    const std::size_t newline = hash_tail.find('\n');
    require(newline != std::string::npos &&
                newline + 1 == hash_tail.size(),
            "checkpoint hash line is not terminal");
    const u64 recorded_payload_hash = parse_u64(
        hash_tail.substr(std::string("payload_fnv1a64=").size(),
                         newline - std::string("payload_fnv1a64=").size()),
        "checkpoint payload hash");
    require(recorded_payload_hash == fnv1a64(payload),
            "checkpoint payload hash mismatch");

    std::map<std::string, std::string> fields;
    std::vector<BlockRecord> block_rows;
    std::istringstream lines(payload);
    std::string line;
    while (std::getline(lines, line)) {
        if (line.empty()) {
            continue;
        }
        if (line.rfind("block=", 0) == 0) {
            block_rows.push_back(parse_checkpoint_block(line));
            continue;
        }
        const std::size_t equals = line.find('=');
        require(equals != std::string::npos,
                "checkpoint line has no key/value separator");
        const std::string key = line.substr(0, equals);
        const auto inserted = fields.emplace(key, line.substr(equals + 1));
        require(inserted.second, "checkpoint has duplicate field: " + key);
    }

    require(required_field(fields, "schema") ==
                "audit-002-e2-chunk-checkpoint-v1",
            "checkpoint schema mismatch");
    require(required_field(fields, "complete") == "true",
            "checkpoint is not complete");
    require(required_field(fields, "completion_marker") ==
                "chunk-complete-v1",
            "checkpoint completion marker mismatch");
    require(required_field(fields, "source_identity") ==
                context.source_identity,
            "checkpoint source identity mismatch");
    require(required_field(fields, "parameter_identity") ==
                context.parameter_identity,
            "checkpoint parameter identity mismatch");
    require(required_field(fields, "tool_versions_identity") ==
                context.tool_versions_identity,
            "checkpoint tool identity mismatch");
    require(required_field(fields, "c6_certificate_identity") ==
                context.c6_identity,
            "checkpoint C6 identity mismatch");
    require(required_field(fields, "dependency_identity") ==
                context.dependency_identity,
            "checkpoint dependency identity mismatch");
    require(required_field(fields, "audit_origin") ==
                std::to_string(kAuditOrigin),
            "checkpoint audit origin mismatch");
    require(required_field(fields, "audit_block_width") ==
                std::to_string(kAuditBlockWidth),
            "checkpoint audit block width mismatch");
    require(required_field(fields, "generator_chunk_width") ==
                std::to_string(kGeneratorChunkWidth),
            "checkpoint generator width mismatch");
    require(required_field(fields, "Q") == u128_to_decimal(kQ),
            "checkpoint Q mismatch");

    ChunkResult result;
    result.spec.id = static_cast<std::size_t>(
        parse_u64(required_field(fields, "chunk_id"), "checkpoint chunk id"));
    result.spec.L = parse_u64(required_field(fields, "L"), "checkpoint L");
    result.spec.R = parse_u64(required_field(fields, "R"), "checkpoint R");
    result.spec.prime_generation_stop = parse_u64(
        required_field(fields, "prime_generation_stop"),
        "checkpoint prime-generation stop");
    result.spec.audit_block_first = static_cast<std::size_t>(parse_u64(
        required_field(fields, "audit_block_first"),
        "checkpoint first block"));
    result.spec.audit_block_last = static_cast<std::size_t>(parse_u64(
        required_field(fields, "audit_block_last"),
        "checkpoint last block"));
    result.generated_prime_count = parse_u64(
        required_field(fields, "generated_prime_count"),
        "checkpoint generated prime count");
    result.pair_count = parse_u64(required_field(fields, "pair_count"),
                                  "checkpoint pair count");
    result.first_pair = parse_optional_u64(
        required_field(fields, "first_pair"), "checkpoint first event");
    result.second_last_pair = parse_optional_u64(
        required_field(fields, "second_last_pair"),
        "checkpoint second-last event");
    result.last_pair = parse_optional_u64(
        required_field(fields, "last_pair"), "checkpoint last event");
    require(parse_u64(required_field(fields, "block_count"),
                      "checkpoint block count") == block_rows.size(),
            "checkpoint block count field disagrees with rows");
    result.blocks = std::move(block_rows);
    result.checkpoint_hash = u128_to_decimal(fnv1a64(full));
    validate_chunk_result(result, expected, block_specs);
    require(result.spec.id == expected.id && result.spec.L == expected.L &&
                result.spec.R == expected.R,
            "checkpoint chunk range does not match its filename");
    return result;
}

std::string checkpoint_payload(const ChunkResult& result,
                               const Context& context) {
    std::ostringstream out;
    out << "schema=audit-002-e2-chunk-checkpoint-v1\n"
        << "complete=true\n"
        << "completion_marker=chunk-complete-v1\n"
        << "source_identity=" << context.source_identity << '\n'
        << "parameter_identity=" << context.parameter_identity << '\n'
        << "tool_versions_identity=" << context.tool_versions_identity << '\n'
        << "c6_certificate_identity=" << context.c6_identity << '\n'
        << "dependency_identity=" << context.dependency_identity << '\n'
        << "audit_origin=" << kAuditOrigin << '\n'
        << "audit_block_width=" << kAuditBlockWidth << '\n'
        << "generator_chunk_width=" << kGeneratorChunkWidth << '\n'
        << "Q=" << u128_to_decimal(kQ) << '\n'
        << "chunk_id=" << result.spec.id << '\n'
        << "L=" << result.spec.L << '\n'
        << "R=" << result.spec.R << '\n'
        << "prime_generation_stop=" << result.spec.prime_generation_stop << '\n'
        << "audit_block_first=" << result.spec.audit_block_first << '\n'
        << "audit_block_last=" << result.spec.audit_block_last << '\n'
        << "generated_prime_count=" << result.generated_prime_count << '\n'
        << "pair_count=" << result.pair_count << '\n'
        << "first_pair=" << optional_u64(result.first_pair) << '\n'
        << "second_last_pair=" << optional_u64(result.second_last_pair) << '\n'
        << "last_pair=" << optional_u64(result.last_pair) << '\n'
        << "block_count=" << result.blocks.size() << '\n';
    for (const BlockRecord& block : result.blocks) {
        out << "block=" << block.spec.id << ',' << block.spec.a << ','
            << block.spec.b << ',' << block.pair_count << ','
            << optional_u64(block.first_pair) << ','
            << optional_u64(block.last_pair) << ','
            << optional_u64(block.second_last_pair) << ','
            << u128_to_decimal(block.spec.slope_num) << ','
            << optional_i128(block.envelope_max) << ','
            << optional_u64(block.argmax_p) << '\n';
    }
    return out.str();
}

void write_atomic(const fs::path& destination, const std::string& contents) {
    fs::create_directories(destination.parent_path());
    require(!fs::exists(destination),
            "refusing to overwrite existing output: " + destination.string());
    fs::path temporary = destination;
    temporary += ".tmp";
    {
        std::ofstream output(temporary, std::ios::binary | std::ios::trunc);
        require(output.good(), "cannot open temporary output: " +
                                 temporary.string());
        output.write(contents.data(),
                     static_cast<std::streamsize>(contents.size()));
        output.flush();
        require(output.good(), "failed while writing temporary output: " +
                                 temporary.string());
    }
    std::error_code error;
    fs::rename(temporary, destination, error);
    require(!error, "atomic rename failed for " + destination.string() + ": " +
                         error.message());
}

void write_checkpoint(const fs::path& path, const ChunkResult& result,
                      const Context& context) {
    const std::string payload = checkpoint_payload(result, context);
    std::ostringstream full;
    full << payload << "payload_fnv1a64=" << fnv1a64(payload) << '\n';
    write_atomic(path, full.str());
}

u64 checkpoint_disk_bytes(const fs::path& root) {
    u64 total = 0;
    if (!fs::exists(root)) {
        return 0;
    }
    for (const fs::directory_entry& entry : fs::directory_iterator(root)) {
        if (!entry.is_regular_file() ||
            entry.path().extension() != ".checkpoint") {
            continue;
        }
        const u64 size = entry.file_size();
        require(total <= std::numeric_limits<u64>::max() - size,
                "checkpoint disk footprint overflows uint64");
        total += size;
    }
    return total;
}

u64 stale_temporary_count(const fs::path& root) {
    u64 count = 0;
    if (!fs::exists(root)) {
        return 0;
    }
    for (const fs::directory_entry& entry : fs::directory_iterator(root)) {
        if (entry.is_regular_file() &&
            entry.path().filename().string().find(".tmp") !=
                std::string::npos) {
            ++count;
        }
    }
    return count;
}

struct ResourceSnapshot {
    double cpu_seconds = 0;
    u64 peak_rss_bytes = 0;
};

ResourceSnapshot resources() {
    struct rusage usage {};
    require(getrusage(RUSAGE_SELF, &usage) == 0,
            "getrusage failed");
    const double user = static_cast<double>(usage.ru_utime.tv_sec) +
                        static_cast<double>(usage.ru_utime.tv_usec) / 1'000'000.0;
    const double system = static_cast<double>(usage.ru_stime.tv_sec) +
                          static_cast<double>(usage.ru_stime.tv_usec) /
                              1'000'000.0;
    u64 rss = static_cast<u64>(usage.ru_maxrss);
#if !defined(__APPLE__)
    require(rss <= std::numeric_limits<u64>::max() / 1024,
            "RSS conversion overflows uint64");
    rss *= 1024;
#endif
    return {user + system, rss};
}

std::string seconds_text(double value) {
    std::ostringstream out;
    out << std::fixed << std::setprecision(6) << value;
    return out.str();
}

std::string make_block_csv(const std::vector<BlockRecord>& blocks,
                           u64& total) {
    std::ostringstream out;
    out << "block_id,a,b_exclusive,prefix_before,pair_count,first_pair,"
           "second_last_pair,last_pair,slope_num,slope_den,envelope_max_num,"
           "argmax_p\n";
    u64 prefix = 0;
    total = 0;
    for (const BlockRecord& block : blocks) {
        out << block.spec.id << ',' << block.spec.a << ',' << block.spec.b
            << ',' << prefix << ',' << block.pair_count << ','
            << optional_u64(block.first_pair) << ','
            << optional_u64(block.second_last_pair) << ','
            << optional_u64(block.last_pair) << ','
            << u128_to_decimal(block.spec.slope_num) << ','
            << u128_to_decimal(kQ) << ','
            << optional_i128(block.envelope_max) << ','
            << optional_u64(block.argmax_p) << '\n';
        require(prefix <= std::numeric_limits<u64>::max() - block.pair_count,
                "prefix recurrence overflows uint64");
        prefix += block.pair_count;
    }
    total = prefix;
    return out.str();
}

std::string make_chunk_csv(const std::vector<ChunkResult>& chunks) {
    std::ostringstream out;
    out << "chunk_id,L,R,prime_generation_start,prime_generation_stop,"
           "audit_block_first,audit_block_last,generated_prime_count,"
           "pair_count,first_pair,second_last_pair,last_pair,status,"
           "checkpoint_hash\n";
    for (const ChunkResult& chunk : chunks) {
        out << chunk.spec.id << ',' << chunk.spec.L << ',' << chunk.spec.R
            << ',' << chunk.spec.L << ',' << chunk.spec.prime_generation_stop
            << ',' << chunk.spec.audit_block_first << ','
            << chunk.spec.audit_block_last << ','
            << chunk.generated_prime_count << ',' << chunk.pair_count << ','
            << optional_u64(chunk.first_pair) << ','
            << optional_u64(chunk.second_last_pair) << ','
            << optional_u64(chunk.last_pair) << ",complete,"
            << chunk.checkpoint_hash << '\n';
    }
    return out.str();
}

std::string json_string(const std::string& value) {
    return "\"" + value + "\"";
}

std::string make_final_boundary_json(const Context& context,
                                     const std::vector<ChunkResult>& chunks,
                                     const std::vector<BlockRecord>& blocks,
                                     u64 total, const LastTwo& last_two,
                                     double full_pass_wall,
                                     double full_pass_cpu,
                                     const ResourceSnapshot& final_resources,
                                     u64 restart_count,
                                     u64 resumed_checkpoint_count,
                                     u64 generated_prime_count,
                                     u64 checkpoint_bytes) {
    require(last_two.previous && last_two.last,
            "complete enumeration did not produce two final events");
    const ChunkResult& final_chunk = chunks.back();
    const BlockRecord& final_block = blocks.back();
    std::ostringstream out;
    out << "{\n"
        << "  \"schema\": \"audit-002-e2-final-boundary-v1\",\n"
        << "  \"status\": \"PASS\",\n"
        << "  \"domain\": {\"lower\": \"" << kAuditOrigin
        << "\", \"upper_exclusive\": \"" << kTargetEnd
        << "\", \"inclusive_last_lower_member\": \""
        << kTargetLastLowerMember << "\"},\n"
        << "  \"final_total_pair_count\": \"" << total << "\",\n"
        << "  \"last_global_lower_member\": \"" << *last_two.last
        << "\",\n"
        << "  \"last_global_cumulative_count\": \"" << total
        << "\",\n"
        << "  \"previous_global_lower_member\": \"" << *last_two.previous
        << "\",\n"
        << "  \"previous_global_cumulative_count\": \"" << (total - 1)
        << "\",\n"
        << "  \"final_generator_chunk\": {\"chunk_id\": \""
        << final_chunk.spec.id << "\", \"L\": \"" << final_chunk.spec.L
        << "\", \"R\": \"" << final_chunk.spec.R
        << "\", \"prime_generation_stop\": \""
        << final_chunk.spec.prime_generation_stop << "\"},\n"
        << "  \"final_audit_block\": {\"block_id\": \""
        << final_block.spec.id << "\", \"a\": \"" << final_block.spec.a
        << "\", \"b_exclusive\": \"" << final_block.spec.b << "\"},\n"
        << "  \"source_parameter_identity\": {\n"
        << "    \"enumerator_source_fnv1a64\": "
        << json_string(context.source_identity) << ",\n"
        << "    \"execution_parameters_fnv1a64\": "
        << json_string(context.parameter_identity) << ",\n"
        << "    \"tool_versions_fnv1a64\": "
        << json_string(context.tool_versions_identity) << ",\n"
        << "    \"c6_certificate_fnv1a64\": "
        << json_string(context.c6_identity) << ",\n"
        << "    \"c6_lower_endpoint\": {\"numerator\": "
        << json_string(context.c6.lower_numerator)
        << ", \"exponent2\": \"" << context.c6.lower_exponent
        << "\"},\n"
        << "    \"dependency_identity\": "
        << json_string(context.dependency_identity) << "\n"
        << "  },\n"
        << "  \"enumeration_metrics\": {\n"
        << "    \"numeric_span\": \"" << (kTargetEnd - kAuditOrigin)
        << "\",\n"
        << "    \"generated_prime_count\": \"" << generated_prime_count
        << "\",\n"
        << "    \"completed_chunks\": \"" << chunks.size() << "\",\n"
        << "    \"completed_blocks\": \"" << blocks.size() << "\",\n"
        << "    \"full_pass_wall_seconds\": "
        << json_string(seconds_text(full_pass_wall)) << ",\n"
        << "    \"full_pass_cpu_seconds\": "
        << json_string(seconds_text(full_pass_cpu)) << ",\n"
        << "    \"peak_rss_bytes\": \"" << final_resources.peak_rss_bytes
        << "\",\n"
        << "    \"restart_count\": \"" << restart_count << "\",\n"
        << "    \"resumed_checkpoint_count\": \""
        << resumed_checkpoint_count << "\",\n"
        << "    \"checkpoint_disk_bytes\": \"" << checkpoint_bytes << "\"\n"
        << "  }\n"
        << "}\n";
    return out.str();
}

std::string make_execution_note(const Context& context,
                                const std::vector<ChunkResult>& chunks,
                                const std::vector<BlockRecord>& blocks,
                                u64 total, const LastTwo& last_two,
                                double slope_wall, double full_pass_wall,
                                double full_pass_cpu,
                                const ResourceSnapshot& final_resources,
                                u64 restart_count,
                                u64 resumed_checkpoint_count,
                                u64 generated_prime_count,
                                u64 checkpoint_bytes) {
    std::ostringstream out;
    out << "# Prime pairs at distance six\n\n"
        << "The enumeration covers all lower primes through the crossing.\n\n"
        << "## Range and method\n\n"
        << "- Domain: `[2,349018493648)`; required prime reach inclusive through "
           "`349018493653`\n"
        << "- Blocks: `2^24`; generator chunks: `2^27`; `Q=2^64`; "
           "one process / one primesieve thread\n"
        << "- Layout: " << blocks.size() << " blocks and " << chunks.size()
        << " chunks; final spans " << (blocks.back().spec.b - blocks.back().spec.a)
        << " and " << (chunks.back().spec.R - chunks.back().spec.L) << "\n"
        << "- Lower bound for the coefficient: `"
        << context.c6.lower_numerator << " * 2^"
        << context.c6.lower_exponent << "`\n\n"
        << "## Slope construction\n\n"
        << "For every half-open block `[a,b)`, the exact integer `b` was injected "
           "into Arb, `log(b)` was rigorously enclosed, and the exact "
           "C6 lower endpoint was divided by the rigorous `log(b)^2` interval. "
           "The outward lower dyadic endpoint was multiplied by `Q` and floored "
           "with FLINT integer arithmetic. Every stored slope numerator was "
           "positive; the exact numerators are in `block_summaries.csv`.\n\n"
        << "## Reducers and checkpoints\n\n"
        << "- Reducer A: two-index difference-6 scan.\n"
        << "- Reducer B: independent rolling predecessor-at-distance-6 scan.\n"
        << "- Both reducers agreed on every chunk, including per-block counts, "
           "envelope maxima and smallest-event argmax.\n"
        << "- Atomic summary-only checkpoints: " << chunks.size()
        << " complete; restart count: " << restart_count
        << "; resumed checkpoints: " << resumed_checkpoint_count << ".\n"
        << "- No complete pair-event list was stored.\n\n"
        << "## Final pairs\n\n"
        << "- Pair-event total: `" << total << "`\n"
        << "- Last lower member: `" << *last_two.last << "` (cumulative `"
        << total << "`)\n"
        << "- Previous lower member: `" << *last_two.previous
        << "` (cumulative `" << (total - 1) << "`)\n\n"
        << "## Measured resources\n\n"
        << "- Slope precomputation wall time: `" << seconds_text(slope_wall)
        << "` seconds\n"
        << "- Complete enumeration pass wall time: `"
        << seconds_text(full_pass_wall) << "` seconds\n"
        << "- Complete enumeration pass CPU time: `"
        << seconds_text(full_pass_cpu) << "` seconds\n"
        << "- Peak RSS: `" << final_resources.peak_rss_bytes << "` bytes\n"
        << "- Numeric span: `" << (kTargetEnd - kAuditOrigin)
        << "`; generated primes: `" << generated_prime_count << "`\n"
        << "- Checkpoint disk footprint: `" << checkpoint_bytes << "` bytes\n\n";
    return out.str();
}

void run_small_range_smoke(const Context& context) {
    constexpr u64 lower = 2;
    constexpr u64 upper = 1'000'001;
    constexpr u64 width = 1ULL << 16;
    const std::vector<BlockSpec> blocks =
        [&]() {
            std::vector<BlockSpec> result;
            for (u64 a = lower; a < upper;) {
                const u64 b = std::min(checked_add_u64(a, width), upper);
                result.push_back(BlockSpec{result.size(), a, b,
                                           make_slope_numerator(b, context.c6)});
                a = b;
            }
            return result;
        }();
    ChunkSpec chunk;
    chunk.id = 0;
    chunk.L = lower;
    chunk.R = upper;
    chunk.prime_generation_stop = checked_add_u64(upper, 5);
    chunk.audit_block_width = width;
    chunk.audit_block_first = 0;
    chunk.audit_block_last = blocks.size() - 1;
    primesieve::set_num_threads(1);
    std::vector<u64> generated;
    primesieve::generate_primes(chunk.L, chunk.prime_generation_stop,
                                &generated);
    validate_generated_primes(generated, chunk);
    const ChunkResult a = reduce_a(generated, chunk, blocks);
    const ChunkResult b = reduce_b(generated, chunk, blocks);
    validate_chunk_result(a, chunk, blocks);
    validate_chunk_result(b, chunk, blocks);
    compare_results(a, b, "small-range smoke");
    std::cout << "E2_SMALL_RANGE_SMOKE=PASS generated_primes="
              << generated.size() << " pair_events=" << a.pair_count << '\n';
}

void run_full(const Context& context) {
    const fs::path checkpoint_root = kCheckpointRoot;
    fs::create_directories(checkpoint_root);
    const u64 restart_count = stale_temporary_count(checkpoint_root);
    const auto total_start = std::chrono::steady_clock::now();
    const std::vector<BlockSpec> block_specs =
        make_blocks(context.c6, kAuditOrigin, kTargetEnd, kAuditBlockWidth);
    const std::vector<ChunkSpec> chunk_specs =
        make_chunks(block_specs, kAuditOrigin, kTargetEnd,
                    kGeneratorChunkWidth);
    const auto slope_end = std::chrono::steady_clock::now();
    const double slope_wall =
        std::chrono::duration<double>(slope_end - total_start).count();
    const ResourceSnapshot enum_start_resources = resources();
    const auto full_pass_start = std::chrono::steady_clock::now();

    std::vector<ChunkResult> chunks;
    chunks.reserve(chunk_specs.size());
    std::vector<BlockRecord> blocks;
    blocks.reserve(block_specs.size());
    for (const BlockSpec& spec : block_specs) {
        BlockRecord block;
        block.spec = spec;
        blocks.push_back(block);
    }
    std::vector<bool> block_complete(block_specs.size(), false);
    u64 resumed_checkpoint_count = 0;
    u64 generated_prime_count = 0;

    for (const ChunkSpec& chunk : chunk_specs) {
        const fs::path checkpoint =
            checkpoint_root /
            ("chunk-" + [&]() {
                std::ostringstream id;
                id << std::setw(6) << std::setfill('0') << chunk.id;
                return id.str();
            }() + ".checkpoint");

        ChunkResult result;
        if (fs::exists(checkpoint)) {
            result = read_checkpoint(checkpoint, chunk, block_specs, context);
            ++resumed_checkpoint_count;
        } else {
            const auto chunk_start = std::chrono::steady_clock::now();
            primesieve::set_num_threads(1);
            std::vector<u64> generated;
            primesieve::generate_primes(chunk.L,
                                        chunk.prime_generation_stop,
                                        &generated);
            validate_generated_primes(generated, chunk);
            require(generated.size() <= std::numeric_limits<u64>::max(),
                    "generated prime count exceeds uint64");
            const ChunkResult reducer_a =
                reduce_a(generated, chunk, block_specs);
            const ChunkResult reducer_b =
                reduce_b(generated, chunk, block_specs);
            validate_chunk_result(reducer_a, chunk, block_specs);
            validate_chunk_result(reducer_b, chunk, block_specs);
            compare_results(reducer_a, reducer_b,
                            "chunk " + std::to_string(chunk.id));
            result = reducer_a;
            const auto chunk_end = std::chrono::steady_clock::now();
            const double chunk_seconds =
                std::chrono::duration<double>(chunk_end - chunk_start).count();
            require(chunk_seconds <= kChunkTimeoutSeconds,
                    "chunk exceeded the frozen timeout cap");
            write_checkpoint(checkpoint, result, context);
            result.checkpoint_hash =
                u128_to_decimal(fnv1a64(read_file(checkpoint)));
        }

        validate_chunk_result(result, chunk, block_specs);
        require(generated_prime_count <=
                    std::numeric_limits<u64>::max() -
                        result.generated_prime_count,
                "generated prime total overflows uint64");
        generated_prime_count += result.generated_prime_count;
        for (std::size_t i = 0; i < result.blocks.size(); ++i) {
            const std::size_t global = chunk.audit_block_first + i;
            require(!block_complete[global],
                    "an audit block was committed more than once");
            blocks[global] = result.blocks[i];
            block_complete[global] = true;
        }
        chunks.push_back(result);

        const ResourceSnapshot current = resources();
        require(current.peak_rss_bytes <= kRssStopCapBytes,
                "peak RSS exceeded the frozen stop cap");
        if (chunk.id % 25 == 0 || chunk.id + 1 == chunk_specs.size()) {
            std::cout << "E2_PROGRESS chunks=" << (chunk.id + 1) << '/'
                      << chunk_specs.size() << " blocks="
                      << (chunk.audit_block_last + 1) << '/'
                      << block_specs.size() << " pairs=" << result.pair_count
                      << " generated_primes=" << result.generated_prime_count
                      << '\n'
                      << std::flush;
        }
    }

    require(chunks.size() == kExpectedChunkCount,
            "not every generator chunk completed");
    require(std::all_of(block_complete.begin(), block_complete.end(),
                        [](bool complete) { return complete; }),
            "not every audit block completed");
    u64 total = 0;
    const std::string block_csv = make_block_csv(blocks, total);
    require(total > 0, "complete enumeration produced no pair events");
    LastTwo last_two = summarize_records(blocks);
    require(last_two.previous && last_two.last,
            "complete enumeration produced fewer than two final events");
    require(chunks.back().last_pair == last_two.last,
            "final chunk and block summaries disagree on last event");
    require(chunks.back().second_last_pair == last_two.previous ||
                chunks.back().pair_count == 1,
            "final chunk does not expose the final two events");

    u64 chunk_pair_total = 0;
    for (const ChunkResult& chunk : chunks) {
        require(chunk_pair_total <=
                    std::numeric_limits<u64>::max() - chunk.pair_count,
                "chunk pair total overflows uint64");
        chunk_pair_total += chunk.pair_count;
    }
    require(chunk_pair_total == total,
            "chunk total does not equal block total");

    const auto full_pass_end = std::chrono::steady_clock::now();
    const ResourceSnapshot final_resources = resources();
    const double full_pass_wall =
        std::chrono::duration<double>(full_pass_end - full_pass_start).count();
    const double full_pass_cpu =
        final_resources.cpu_seconds - enum_start_resources.cpu_seconds;
    const u64 checkpoint_bytes = checkpoint_disk_bytes(checkpoint_root);

    const fs::path output_root = kOutputDirectory;
    write_atomic(output_root / "chunk_manifest.csv", make_chunk_csv(chunks));
    write_atomic(output_root / "block_summaries.csv", block_csv);
    write_atomic(output_root / "final_boundary.json",
                 make_final_boundary_json(
                     context, chunks, blocks, total, last_two, full_pass_wall,
                     full_pass_cpu, final_resources, restart_count,
                     resumed_checkpoint_count, generated_prime_count,
                     checkpoint_bytes));
    write_atomic(output_root / "E2_EXECUTION.md",
                 make_execution_note(
                     context, chunks, blocks, total, last_two, slope_wall,
                     full_pass_wall, full_pass_cpu, final_resources,
                     restart_count, resumed_checkpoint_count,
                     generated_prime_count, checkpoint_bytes));

    const double total_wall = std::chrono::duration<double>(
                                  std::chrono::steady_clock::now() - total_start)
                                  .count();
    std::cout << "E2_STATUS=PASS\n"
              << "domain_start=" << kAuditOrigin
              << " domain_end=" << kTargetEnd << '\n'
              << "chunks=" << chunks.size() << '/' << kExpectedChunkCount
              << " blocks=" << blocks.size() << '/' << kExpectedBlockCount
              << '\n'
              << "generated_prime_count=" << generated_prime_count << '\n'
              << "pair_event_count=" << total << '\n'
              << "last_global_lower_member=" << *last_two.last
              << " last_global_cumulative_count=" << total << '\n'
              << "previous_global_lower_member=" << *last_two.previous
              << " previous_global_cumulative_count=" << (total - 1) << '\n'
              << "slope_generation_wall_seconds=" << seconds_text(slope_wall)
              << '\n'
              << "full_pass_wall_seconds=" << seconds_text(full_pass_wall)
              << '\n'
              << "full_pass_cpu_seconds=" << seconds_text(full_pass_cpu)
              << '\n'
              << "total_e2_wall_seconds=" << seconds_text(total_wall) << '\n'
              << "peak_rss_bytes=" << final_resources.peak_rss_bytes << '\n'
              << "restart_count=" << restart_count
              << " resumed_checkpoint_count=" << resumed_checkpoint_count
              << '\n'
              << "checkpoint_disk_bytes=" << checkpoint_bytes << '\n'
              << "A_B_EQUALITY=PASS\n"
              << "OUTPUTS=PASS\n";
}

}  // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 1 || (argc == 2 &&
                              std::string(argv[1]) == "--small-range-smoke"),
                "usage: enumerate_gap6 [--small-range-smoke]");
        const Context context = load_context();
        if (argc == 2) {
            run_small_range_smoke(context);
        } else {
            run_full(context);
        }
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "E2_STATUS=BLOCKED " << error.what() << '\n';
        return 1;
    }
}
