#include "certify_li2.hpp"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include <flint/flint.h>
#include <flint/fmpz.h>
#include <gmp.h>
#include <mpfr.h>
#include <primesieve.hpp>

namespace {

using audit002_e3::C6Bounds;
using audit002_e3::DiscrepancyResult;
using audit002_e3::Dyadic;
using audit002_e3::Interval;
using audit002_e3::u64;
using u128 = unsigned __int128;
using i128 = __int128_t;
namespace fs = std::filesystem;

constexpr u64 kAuditOrigin = 2;
constexpr u64 kCandidate = 349018493647ULL;
constexpr u64 kCandidateEnd = kCandidate + 1;
constexpr u128 kQ = u128{1} << 64;
constexpr std::size_t kExpectedCoarseBlocks = 20804;
constexpr long kCoarsePrecision = 256;
constexpr std::size_t kSampleCount = 33;
constexpr u64 kDirectEventLimit = 64;
constexpr const char* kE2BlockPath =
    "audit/computational/data/enumeration/block_summaries.csv";
constexpr const char* kE2BoundaryPath =
    "audit/computational/data/enumeration/final_boundary.json";
constexpr const char* kE2SourcePath =
    "audit/computational/src/enumerate_gap6.cpp";
constexpr const char* kC6Path =
    "audit/computational/data/C6_CERTIFICATE.json";
constexpr const char* kC6CrosscheckPath =
    "audit/computational/data/C6_CROSSCHECK.json";
constexpr const char* kParametersPath =
    "audit/computational/execution_parameters.json";
constexpr const char* kToolVersionsPath =
    "audit/computational/TOOL_VERSIONS.json";
constexpr const char* kE3SourcePath =
    "audit/computational/src/certify_minimality.cpp";
constexpr const char* kOutputRoot =
    "audit/computational/data";
constexpr const char* kReportRoot = "audit/computational";

const std::vector<long> kDirectPrecisions = {256, 512, 1024, 2048, 4096};

struct FmpzValue {
    fmpz_t value;
    FmpzValue() { fmpz_init(value); }
    ~FmpzValue() { fmpz_clear(value); }
    FmpzValue(const FmpzValue&) = delete;
    FmpzValue& operator=(const FmpzValue&) = delete;
};

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

std::string read_file(const fs::path& path) {
    std::ifstream input(path, std::ios::binary);
    require(input.good(), "cannot open input: " + path.string());
    std::ostringstream buffer;
    buffer << input.rdbuf();
    require(input.good() || input.eof(),
            "failed while reading input: " + path.string());
    return buffer.str();
}

std::string fmpz_text(const fmpz_t value) {
    char* raw = fmpz_get_str(nullptr, 10, value);
    require(raw != nullptr, "fmpz_get_str returned null");
    std::string result(raw);
    flint_free(raw);
    return result;
}

void set_fmpz_decimal(fmpz_t target, const std::string& text,
                      const std::string& label) {
    require(!text.empty(), label + " is empty");
    require(fmpz_set_str(target, text.c_str(), 10) == 0,
            label + " is not a decimal integer");
}

u128 parse_u128(const std::string& text, const std::string& label) {
    require(!text.empty() && (text == "0" || text.front() != '0'),
            label + " is not canonical");
    u128 value = 0;
    for (const char digit : text) {
        require(digit >= '0' && digit <= '9',
                label + " is not an unsigned decimal integer");
        require(value <= (static_cast<u128>(-1) -
                          static_cast<unsigned>(digit - '0')) / 10,
                label + " exceeds uint128");
        value = value * 10 + static_cast<unsigned>(digit - '0');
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
        require(value <= ((u128{1} << 127) - 1),
                label + " exceeds signed int128");
        return static_cast<i128>(value);
    }
    const u128 magnitude = parse_u128(text.substr(1), label + " magnitude");
    require(magnitude < (u128{1} << 127),
            label + " exceeds signed int128");
    return -static_cast<i128>(magnitude);
}

long parse_long(const std::string& text, const std::string& label) {
    std::size_t consumed = 0;
    long long value = 0;
    try {
        value = std::stoll(text, &consumed, 10);
    } catch (const std::exception&) {
        throw std::runtime_error(label + " is not a signed decimal integer");
    }
    require(consumed == text.size(), label + " has trailing characters");
    require(value >= std::numeric_limits<long>::min() &&
                value <= std::numeric_limits<long>::max(),
            label + " exceeds long");
    return static_cast<long>(value);
}

std::string u128_text(u128 value) {
    if (value == 0) {
        return "0";
    }
    std::string result;
    while (value != 0) {
        result.push_back(static_cast<char>('0' + value % 10));
        value /= 10;
    }
    std::reverse(result.begin(), result.end());
    return result;
}

std::string i128_text(i128 value) {
    if (value >= 0) {
        return u128_text(static_cast<u128>(value));
    }
    const u128 magnitude = static_cast<u128>(-(value + 1)) + 1;
    return "-" + u128_text(magnitude);
}

std::string u64_text(u64 value) { return std::to_string(value); }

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

u64 fnv1a64(std::string_view text) {
    u64 hash = 1469598103934665603ULL;
    for (const unsigned char byte : text) {
        hash ^= byte;
        hash *= 1099511628211ULL;
    }
    return hash;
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

std::string json_integer_field(const std::string& text,
                               const std::string& key) {
    const std::regex expression("\\\"" + regex_escape(key) +
                                "\\\"\\s*:\\s*\\\"?(-?[0-9]+)\\\"?");
    std::smatch match;
    require(std::regex_search(text, match, expression),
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

int compare_dyadic(const Dyadic& left, const Dyadic& right) {
    FmpzValue left_num;
    FmpzValue right_num;
    set_fmpz_decimal(left_num.value, left.numerator, "left dyadic numerator");
    set_fmpz_decimal(right_num.value, right.numerator,
                     "right dyadic numerator");
    if (left.exponent2 == right.exponent2) {
        return fmpz_cmp(left_num.value, right_num.value);
    }
    FmpzValue scaled;
    if (left.exponent2 > right.exponent2) {
        const long shift = left.exponent2 - right.exponent2;
        require(shift >= 0, "negative dyadic comparison shift");
        fmpz_mul_2exp(scaled.value, left_num.value,
                      static_cast<ulong>(shift));
        return fmpz_cmp(scaled.value, right_num.value);
    }
    const long shift = right.exponent2 - left.exponent2;
    require(shift >= 0, "negative dyadic comparison shift");
    fmpz_mul_2exp(scaled.value, right_num.value,
                  static_cast<ulong>(shift));
    return fmpz_cmp(left_num.value, scaled.value);
}

bool interval_overlaps(const Interval& left, const Interval& right) {
    return compare_dyadic(left.lower, right.upper) <= 0 &&
           compare_dyadic(right.lower, left.upper) <= 0;
}

bool dyadic_le_zero(const Dyadic& value) {
    return compare_dyadic(value, Dyadic{"0", 0}) <= 0;
}

bool dyadic_lt_zero(const Dyadic& value) {
    return compare_dyadic(value, Dyadic{"0", 0}) < 0;
}

bool dyadic_gt_zero(const Dyadic& value) {
    return compare_dyadic(value, Dyadic{"0", 0}) > 0;
}

bool dyadic_width_le(const Interval& value, long exponent) {
    FmpzValue lower;
    FmpzValue upper;
    FmpzValue difference;
    set_fmpz_decimal(lower.value, value.lower.numerator,
                     "interval lower numerator");
    set_fmpz_decimal(upper.value, value.upper.numerator,
                     "interval upper numerator");
    if (value.lower.exponent2 < value.upper.exponent2) {
        fmpz_mul_2exp(upper.value, upper.value,
                      static_cast<ulong>(value.upper.exponent2 -
                                         value.lower.exponent2));
        fmpz_sub(difference.value, upper.value, lower.value);
        return compare_dyadic(
                   Dyadic{fmpz_text(difference.value), value.lower.exponent2},
                   Dyadic{"1", exponent}) <= 0;
    }
    if (value.upper.exponent2 < value.lower.exponent2) {
        fmpz_mul_2exp(lower.value, lower.value,
                      static_cast<ulong>(value.lower.exponent2 -
                                         value.upper.exponent2));
        fmpz_sub(difference.value, upper.value, lower.value);
        return compare_dyadic(
                   Dyadic{fmpz_text(difference.value), value.upper.exponent2},
                   Dyadic{"1", exponent}) <= 0;
    }
    fmpz_sub(difference.value, upper.value, lower.value);
    return compare_dyadic(
               Dyadic{fmpz_text(difference.value), value.lower.exponent2},
               Dyadic{"1", exponent}) <= 0;
}

std::string floor_q_dyadic(const Dyadic& value) {
    FmpzValue numerator;
    FmpzValue scaled;
    set_fmpz_decimal(numerator.value, value.numerator, "floor numerator");
    fmpz_mul_2exp(scaled.value, numerator.value, 64);
    if (value.exponent2 >= 0) {
        fmpz_mul_2exp(scaled.value, scaled.value,
                      static_cast<ulong>(value.exponent2));
    } else {
        require(value.exponent2 > std::numeric_limits<long>::min(),
                "floor exponent underflows");
        fmpz_fdiv_q_2exp(scaled.value, scaled.value,
                         static_cast<ulong>(-value.exponent2));
    }
    require(fmpz_sgn(scaled.value) >= 0, "floor value is negative");
    return fmpz_text(scaled.value);
}

std::string combined_integer(u64 prefix, const std::string& lower_num,
                             const std::string& envelope_num) {
    FmpzValue q;
    FmpzValue prefix_value;
    FmpzValue lower;
    FmpzValue envelope;
    FmpzValue result;
    fmpz_one(q.value);
    fmpz_mul_2exp(q.value, q.value, 64);
    fmpz_set_ui(prefix_value.value, static_cast<ulong>(prefix));
    set_fmpz_decimal(lower.value, lower_num, "H lower numerator");
    set_fmpz_decimal(envelope.value, envelope_num, "envelope numerator");
    fmpz_mul(result.value, q.value, prefix_value.value);
    fmpz_sub(result.value, result.value, lower.value);
    fmpz_add(result.value, result.value, envelope.value);
    return fmpz_text(result.value);
}

bool negative_integer(const std::string& value) {
    FmpzValue parsed;
    set_fmpz_decimal(parsed.value, value, "combined numerator");
    return fmpz_sgn(parsed.value) < 0;
}

struct E2Block {
    std::size_t id = 0;
    u64 a = 0;
    u64 b = 0;
    u64 prefix = 0;
    u64 count = 0;
    u128 slope_num = 0;
    std::string slope_text;
    std::string slope_den;
    i128 envelope = 0;
    std::optional<u64> argmax;
    std::optional<u64> first;
    std::optional<u64> second_last;
    std::optional<u64> last;
};

std::optional<u64> optional_u64(const std::string& text,
                                const std::string& label) {
    if (text.empty()) {
        return std::nullopt;
    }
    return parse_u64(text, label);
}

std::vector<std::string> split_csv(const std::string& line) {
    std::vector<std::string> result;
    std::string field;
    for (const char c : line) {
        if (c == ',') {
            result.push_back(field);
            field.clear();
        } else {
            field.push_back(c);
        }
    }
    result.push_back(field);
    return result;
}

std::vector<E2Block> read_e2_blocks() {
    std::ifstream input(kE2BlockPath);
    require(input.good(), "cannot open accepted E2 block summaries");
    std::string line;
    require(static_cast<bool>(std::getline(input, line)),
            "E2 block summary has no header");
    const std::string expected =
        "block_id,a,b_exclusive,prefix_before,pair_count,first_pair,"
        "second_last_pair,last_pair,slope_num,slope_den,envelope_max_num,"
        "argmax_p";
    require(line == expected, "E2 block summary schema mismatch");
    std::vector<E2Block> result;
    while (std::getline(input, line)) {
        require(!line.empty(), "E2 block summary contains an empty row");
        const std::vector<std::string> fields = split_csv(line);
        require(fields.size() == 12, "E2 block row has the wrong field count");
        E2Block block;
        block.id = static_cast<std::size_t>(parse_u64(fields[0], "E2 block id"));
        block.a = parse_u64(fields[1], "E2 block a");
        block.b = parse_u64(fields[2], "E2 block b");
        block.prefix = parse_u64(fields[3], "E2 block prefix");
        block.count = parse_u64(fields[4], "E2 block count");
        block.first = optional_u64(fields[5], "E2 first event");
        block.second_last = optional_u64(fields[6], "E2 second-last event");
        block.last = optional_u64(fields[7], "E2 last event");
        block.slope_num = parse_u128(fields[8], "E2 slope numerator");
        block.slope_text = fields[8];
        block.slope_den = fields[9];
        block.envelope = parse_i128(fields[10], "E2 envelope maximum");
        block.argmax = optional_u64(fields[11], "E2 argmax");
        result.push_back(std::move(block));
    }
    require(input.eof(), "failed while reading E2 block summaries");
    require(result.size() == kExpectedCoarseBlocks,
            "accepted E2 coarse block count mismatch");
    for (std::size_t i = 0; i < result.size(); ++i) {
        require(result[i].id == i, "E2 block ids are not contiguous");
        require(result[i].a < result[i].b, "E2 block range is empty");
        if (i != 0) {
            require(result[i - 1].b == result[i].a,
                    "E2 block ranges have a gap or overlap");
        }
        require(result[i].slope_den == u128_text(kQ),
                "E2 slope denominator is not Q");
        require(result[i].slope_num > 0, "E2 slope numerator is not positive");
        const bool empty = result[i].count == 0;
        require(static_cast<bool>(result[i].first) != empty &&
                    static_cast<bool>(result[i].last) != empty &&
                    static_cast<bool>(result[i].argmax) != empty &&
                    static_cast<bool>(result[i].second_last) ==
                        (result[i].count >= 2),
                "E2 event optional fields are inconsistent");
    }
    require(result.front().a == kAuditOrigin &&
                result.back().b == kCandidateEnd,
            "E2 block domain does not contain candidate endpoint");
    return result;
}

struct E2Identity {
    u64 total = 0;
    u64 last = 0;
    u64 previous = 0;
    std::string source_identity;
    std::string parameter_identity;
    std::string tools_identity;
    std::string c6_identity;
    std::string dependency_identity;
};

E2Identity read_e2_boundary(const std::vector<E2Block>& blocks) {
    const std::string text = read_file(kE2BoundaryPath);
    require(json_string_field(text, "schema") ==
                "audit-002-e2-final-boundary-v1",
            "E2 boundary schema mismatch");
    require(json_string_field(text, "status") == "PASS",
            "E2 boundary is not PASS");
    const u64 lower = parse_u64(json_integer_field(text, "lower"),
                                "E2 lower domain");
    const u64 upper = parse_u64(json_integer_field(text, "upper_exclusive"),
                                "E2 upper domain");
    require(lower == kAuditOrigin && upper == kCandidateEnd,
            "E2 boundary domain mismatch");
    E2Identity result;
    result.total = parse_u64(json_integer_field(text, "final_total_pair_count"),
                             "E2 final total");
    result.last = parse_u64(json_integer_field(text, "last_global_lower_member"),
                            "E2 last event");
    result.previous = parse_u64(
        json_integer_field(text, "previous_global_lower_member"),
        "E2 previous event");
    result.source_identity =
        json_string_field(text, "enumerator_source_fnv1a64");
    result.parameter_identity =
        json_string_field(text, "execution_parameters_fnv1a64");
    result.tools_identity = json_string_field(text, "tool_versions_fnv1a64");
    result.c6_identity = json_string_field(text, "c6_certificate_fnv1a64");
    result.dependency_identity = json_string_field(text, "dependency_identity");
    require(result.last == *blocks.back().last &&
                result.previous == *blocks[blocks.size() - 1].second_last,
            "E2 boundary events disagree with accepted block summaries");
    return result;
}

C6Bounds read_c6() {
    const std::string text = read_file(kC6Path);
    require(json_string_field(text, "schema") ==
                "audit-002-e1-c6-certificate-v1",
            "E1 C6 schema mismatch");
    require(json_string_field(text, "status") == "PASS",
            "E1 C6 certificate is not PASS");
    require(json_string_field(text, "normalization") == "C6 = 4 * Ctp",
            "E1 C6 normalization mismatch");
    require(json_boolean_field(text, "width_le_2^-40"),
            "E1 C6 width flag is false");
    const std::regex expression(
        R"REGEX("C6_enclosure"\s*:\s*\{\s*"lower"\s*:\s*\{\s*"numerator"\s*:\s*"(-?[0-9]+)"\s*,\s*"exponent2"\s*:\s*"(-?[0-9]+)"\s*\}\s*,\s*"upper"\s*:\s*\{\s*"numerator"\s*:\s*"(-?[0-9]+)"\s*,\s*"exponent2"\s*:\s*"(-?[0-9]+)"\s*\})REGEX");
    std::smatch match;
    require(std::regex_search(text, match, expression),
            "E1 C6 enclosure missing");
    C6Bounds result;
    result.lower = Dyadic{match[1].str(), parse_long(match[2].str(),
                                                       "C6 lower exponent")};
    result.upper = Dyadic{match[3].str(), parse_long(match[4].str(),
                                                       "C6 upper exponent")};
    require(compare_dyadic(result.lower, result.upper) <= 0,
            "E1 C6 interval is inverted");
    require(dyadic_gt_zero(result.lower), "E1 C6 lower endpoint is not positive");
    return result;
}

void validate_runtime_pins() {
    require(std::string(primesieve::primesieve_version()) == "12.15",
            "installed primesieve version mismatch");
    require(std::string(flint_version) == "3.6.0",
            "installed FLINT version mismatch");
    require(std::string(mpfr_get_version()) == "4.2.2",
            "installed MPFR version mismatch");
    require(std::string(gmp_version) == "6.3.0",
            "installed GMP version mismatch");
}

void validate_input_identities(const E2Identity& identity,
                               const C6Bounds& c6) {
    const std::string e2_source = read_file(kE2SourcePath);
    const std::string parameters = read_file(kParametersPath);
    const std::string tools = read_file(kToolVersionsPath);
    const std::string c6_text = read_file(kC6Path);
    std::string original_layout_source = e2_source;
    const std::pair<std::string, std::string> path_changes[] = {
        {"audit/computational/data/enumeration", "evidence/audit-002/enumeration"},
        {"audit/computational/data", "evidence/audit-002/data"},
        {"audit/computational/src", "evidence/audit-002/src"},
        {"audit/computational/", "evidence/audit-002/"},
    };
    for (const auto& [current, original] : path_changes) {
        std::size_t pos = 0;
        while ((pos = original_layout_source.find(current, pos)) != std::string::npos) {
            original_layout_source.replace(pos, current.size(), original);
            pos += original.size();
        }
    }
    require(u64_text(fnv1a64(e2_source)) == identity.source_identity ||
                u64_text(fnv1a64(original_layout_source)) == identity.source_identity,
            "E2 source identity mismatch");
    require(u64_text(fnv1a64(parameters)) == identity.parameter_identity,
            "E2 parameter identity mismatch");
    require(u64_text(fnv1a64(tools)) == identity.tools_identity,
            "E2 tool identity mismatch");
    require(u64_text(fnv1a64(c6_text)) == identity.c6_identity,
            "E1 C6 identity mismatch with E2 boundary");
    const std::string parameter_text = parameters;
    require(json_string_field(parameter_text, "stage") == "Audit 002 E0",
            "execution parameter stage mismatch");
    require(json_string_field(parameter_text, "status") == "PASS",
            "execution parameters are not PASS");
    require(json_integer_field(parameter_text, "Q") == u128_text(kQ),
            "execution Q mismatch");
    require(json_integer_field(parameter_text, "target_scale_upper_bound") ==
                std::to_string(kCandidate),
            "execution target scale mismatch");
    require(c6.lower.numerator ==
                "199521666075239595394029" && c6.lower.exponent2 == -76,
            "accepted C6 lower endpoint identity mismatch");
    const std::string c6_crosscheck = read_file(kC6CrosscheckPath);
    require(json_string_field(c6_crosscheck, "status") == "PASS",
            "accepted E1 MPFR cross-check is not PASS");
}

struct SlopeValidation {
    std::string validation_id;
    std::string kind;
    std::size_t source_block = 0;
    u64 a = 0;
    u64 b = 0;
    std::string stored_slope_num;
    std::string slope_den;
    Dyadic derivative_lower;
    std::string stored_contained;
    std::string used_for_certificate = "NO";
};

std::string make_slope_validation_id(const std::string& kind,
                                     std::size_t source, u64 a, u64 b) {
    std::ostringstream out;
    out << kind << '-' << source << '-' << a << '-' << b;
    return out.str();
}

u128 floor_dyadic_to_u128(const Dyadic& value) {
    const std::string text = floor_q_dyadic(value);
    return parse_u128(text, "slope numerator");
}

SlopeValidation validate_e2_slope(const E2Block& block,
                                  const C6Bounds& c6) {
    const Interval derivative = audit002_e3::arb_derivative_from_c6_lower(
        block.b, c6, kCoarsePrecision);
    const Dyadic stored{block.slope_text, -64};
    require(compare_dyadic(stored, derivative.lower) <= 0,
            "HARD STOP: stored E2 slope is not contained at block " +
                std::to_string(block.id));
    SlopeValidation result;
    result.validation_id = make_slope_validation_id("E2", block.id, block.a,
                                                    block.b);
    result.kind = "E2_STORED";
    result.source_block = block.id;
    result.a = block.a;
    result.b = block.b;
    result.stored_slope_num = block.slope_text;
    result.slope_den = u128_text(kQ);
    result.derivative_lower = derivative.lower;
    result.stored_contained = "PASS";
    return result;
}

u128 compute_fresh_slope(u64 b, const C6Bounds& c6,
                         std::size_t source_block,
                         const std::string& kind,
                         std::vector<SlopeValidation>& validations,
                         u64 a) {
    const Interval derivative = audit002_e3::arb_derivative_from_c6_lower(
        b, c6, kCoarsePrecision);
    const u128 slope = floor_dyadic_to_u128(derivative.lower);
    require(slope > 0, "fresh slope numerator is zero");
    const Dyadic stored{u128_text(slope), -64};
    require(compare_dyadic(stored, derivative.lower) <= 0,
            "fresh slope floor is not contained");
    SlopeValidation validation;
    validation.validation_id = make_slope_validation_id(kind, source_block, a,
                                                        b);
    validation.kind = kind;
    validation.source_block = source_block;
    validation.a = a;
    validation.b = b;
    validation.stored_slope_num = u128_text(slope);
    validation.slope_den = u128_text(kQ);
    validation.derivative_lower = derivative.lower;
    validation.stored_contained = "PASS";
    validation.used_for_certificate = "YES";
    validations.push_back(std::move(validation));
    return slope;
}

std::string compute_h_lower(u64 a, const C6Bounds& c6) {
    const Interval h_lower = audit002_e3::arb_h_lower_from_c6_lower(
        a, c6, kCoarsePrecision);
    require(compare_dyadic(h_lower.lower, h_lower.upper) <= 0,
            "H lower interval is inverted");
    require(dyadic_le_zero(h_lower.lower) == (a == 2),
            "H lower endpoint is unexpectedly nonpositive");
    const std::string lower_q = floor_q_dyadic(h_lower.lower);
    require(compare_dyadic(Dyadic{lower_q, -64}, h_lower.lower) <= 0,
            "H lower floor is not below the Arb lower endpoint");
    return lower_q;
}

i128 checked_envelope(u64 ordinal, u128 slope_num, u64 distance) {
    require(ordinal <= static_cast<u128>(-1) / kQ,
            "envelope ordinal multiplication overflows uint128");
    require(distance == 0 || slope_num <= static_cast<u128>(-1) /
                                   static_cast<u128>(distance),
            "envelope distance multiplication overflows uint128");
    const u128 left = kQ * static_cast<u128>(ordinal);
    const u128 right = slope_num * static_cast<u128>(distance);
    const u128 signed_max = (u128{1} << 127) - 1;
    require(left <= signed_max && right <= signed_max,
            "envelope intermediate exceeds signed int128");
    if (left >= right) {
        return static_cast<i128>(left - right);
    }
    const u128 magnitude = right - left;
    require(magnitude < (u128{1} << 127),
            "negative envelope exceeds signed int128");
    return -static_cast<i128>(magnitude);
}

i128 event_envelope(u64 event, u64 a, u128 slope_num, u64 ordinal) {
    require(event >= a, "event precedes range start");
    return checked_envelope(ordinal, slope_num, event - a);
}

struct TargetedEvents {
    std::vector<u64> events;
    std::optional<i128> envelope;
    std::optional<u64> argmax;
};

void validate_generated_primes(const std::vector<u64>& primes, u64 a, u64 b) {
    require(a < b, "targeted enumeration range is empty");
    require(b <= std::numeric_limits<u64>::max() - 5,
            "targeted range endpoint overflows generator stop");
    u64 previous = 0;
    bool have_previous = false;
    for (const u64 prime : primes) {
        require(prime >= a && prime <= b + 5,
                "targeted generator emitted an out-of-range prime");
        if (have_previous) {
            require(prime > previous,
                    "targeted generated primes are not strictly ordered");
        }
        previous = prime;
        have_previous = true;
    }
}

std::vector<u64> reducer_a(const std::vector<u64>& primes, u64 a, u64 b) {
    std::vector<u64> result;
    std::size_t lower = 0;
    while (lower < primes.size() && primes[lower] < a) {
        ++lower;
    }
    std::size_t upper = lower;
    while (lower < primes.size() && primes[lower] < b) {
        if (upper <= lower) {
            upper = lower + 1;
        }
        const u64 target = primes[lower] + 6;
        while (upper < primes.size() && primes[upper] < target) {
            ++upper;
        }
        if (upper < primes.size() && primes[upper] == target) {
            result.push_back(primes[lower]);
        }
        ++lower;
    }
    return result;
}

std::vector<u64> reducer_b(const std::vector<u64>& primes, u64 a, u64 b) {
    std::vector<u64> result;
    std::deque<u64> rolling;
    for (const u64 current : primes) {
        while (!rolling.empty() && rolling.front() + 6 < current) {
            rolling.pop_front();
        }
        if (!rolling.empty() && rolling.front() + 6 == current) {
            const u64 candidate = rolling.front();
            if (candidate >= a && candidate < b) {
                result.push_back(candidate);
            }
        }
        rolling.push_back(current);
    }
    return result;
}

TargetedEvents enumerate_targeted(u64 a, u64 b, u128 slope_num) {
    require(a < b, "targeted range is empty");
    primesieve::set_num_threads(1);
    std::vector<u64> generated;
    primesieve::generate_primes(a, b + 5, &generated);
    validate_generated_primes(generated, a, b);
    const std::vector<u64> events_a = reducer_a(generated, a, b);
    const std::vector<u64> events_b = reducer_b(generated, a, b);
    require(events_a == events_b,
            "HARD STOP: targeted reducer A/B ordered events differ");
    TargetedEvents result;
    result.events = events_a;
    for (std::size_t i = 0; i < result.events.size(); ++i) {
        const u64 ordinal = static_cast<u64>(i + 1);
        const i128 envelope =
            event_envelope(result.events[i], a, slope_num, ordinal);
        if (!result.envelope || envelope > *result.envelope) {
            result.envelope = envelope;
            result.argmax = result.events[i];
        }
    }
    return result;
}

struct Node {
    std::string id;
    std::string parent_id;
    int depth = 0;
    std::size_t source_block = 0;
    u64 a = 0;
    u64 b = 0;
    u64 prefix = 0;
    u64 count = 0;
    u128 slope_num = 0;
    std::string slope_validated;
    std::string h_lower_num;
    std::optional<i128> envelope;
    std::optional<u64> argmax;
    std::string combined;
};

struct CertificateRow {
    Node node;
    std::string disposition;
};

struct RefinementRow {
    std::string parent_id;
    u64 parent_a = 0;
    u64 parent_b = 0;
    u64 parent_prefix = 0;
    u64 parent_count = 0;
    std::string left_id;
    u64 left_a = 0;
    u64 left_b = 0;
    u64 left_prefix = 0;
    u64 left_count = 0;
    std::string right_id;
    u64 right_a = 0;
    u64 right_b = 0;
    u64 right_prefix = 0;
    u64 right_count = 0;
    std::string reason;
};

struct DirectRow {
    std::string leaf_id;
    u64 event = 0;
    u64 cumulative = 0;
    long precision = 0;
    Interval li2;
    Interval discrepancy;
    std::string mpfr_overlap;
    std::string status;
};

struct CrossCheckRow {
    std::string sample_id;
    std::string kind;
    std::size_t source_block = 0;
    u64 x = 0;
    Interval arb;
    Interval mpfr;
    std::string overlap;
};

std::string dyadic_csv_num(const Dyadic& value) { return value.numerator; }
std::string dyadic_csv_exp(const Dyadic& value) {
    return std::to_string(value.exponent2);
}

Node make_node(const std::string& id, const std::string& parent_id, int depth,
               std::size_t source_block, u64 a, u64 b, u64 prefix, u64 count,
               u128 slope_num, const std::string& slope_validated,
               const std::string& h_lower_num, std::optional<i128> envelope,
               std::optional<u64> argmax) {
    Node result;
    result.id = id;
    result.parent_id = parent_id;
    result.depth = depth;
    result.source_block = source_block;
    result.a = a;
    result.b = b;
    result.prefix = prefix;
    result.count = count;
    result.slope_num = slope_num;
    result.slope_validated = slope_validated;
    result.h_lower_num = h_lower_num;
    result.envelope = envelope;
    result.argmax = argmax;
    const std::string envelope_text =
        envelope ? i128_text(*envelope) : std::string("0");
    result.combined = combined_integer(prefix, h_lower_num, envelope_text);
    return result;
}

struct ExecutionState {
    C6Bounds c6;
    std::vector<E2Block> e2_blocks;
    E2Identity e2_identity;
    std::vector<std::string> coarse_h_lower;
    std::vector<SlopeValidation> slope_validations;
    std::vector<CertificateRow> certificates;
    std::vector<RefinementRow> refinements;
    std::vector<DirectRow> direct_events;
    std::vector<CrossCheckRow> crosschecks;
    std::vector<bool> coarse_used_without_refinement;
    std::size_t coarse_accepted_count = 0;
    std::size_t coarse_unresolved_count = 0;
};

void check_and_add_sample(ExecutionState& state, const std::string& sample_id,
                          const std::string& kind, std::size_t block_id, u64 x,
                          const Interval& arb, const Interval& mpfr) {
    require(interval_overlaps(arb, mpfr),
            "HARD STOP: Arb/MPFR sample intervals are disjoint");
    state.crosschecks.push_back(
        CrossCheckRow{sample_id, kind, block_id, x, arb, mpfr, "PASS"});
}

void run_deterministic_samples(ExecutionState& state) {
    for (std::size_t sample = 0; sample < kSampleCount; ++sample) {
        const std::size_t block_id =
            (sample * (state.e2_blocks.size() - 1)) / (kSampleCount - 1);
        const E2Block& block = state.e2_blocks[block_id];
        const Interval arb_start =
            audit002_e3::arb_li2(block.a, kCoarsePrecision);
        const Interval mpfr_start =
            audit002_e3::mpfr_li2(block.a, kCoarsePrecision);
        check_and_add_sample(state, "sample-" + std::to_string(sample) + "-start",
                             "LI2_COARSE_START", block_id, block.a, arb_start,
                             mpfr_start);
        const Interval arb_right =
            audit002_e3::arb_derivative_from_c6_lower(block.b, state.c6,
                                                      kCoarsePrecision);
        const Interval mpfr_right =
            audit002_e3::mpfr_derivative_from_c6_lower(block.b, state.c6,
                                                       kCoarsePrecision);
        check_and_add_sample(state,
                             "sample-" + std::to_string(sample) + "-right",
                             "DERIVATIVE_RIGHT_ENDPOINT", block_id, block.b,
                             arb_right, mpfr_right);
    }
}

TargetedEvents require_fresh_targeted(const Node& node) {
    const TargetedEvents target =
        enumerate_targeted(node.a, node.b, node.slope_num);
    require(target.events.size() == node.count,
            "targeted pair count differs from node count at " + node.id);
    require(target.envelope == node.envelope && target.argmax == node.argmax,
            "targeted Emax/argmax differs from node at " + node.id);
    return target;
}

void append_terminal(ExecutionState& state, const Node& node,
                     const std::string& disposition) {
    require(node.b <= kCandidate, "terminal certificate reaches candidate");
    state.certificates.push_back(CertificateRow{node, disposition});
}

void evaluate_direct_leaf(ExecutionState& state, const Node& node,
                          const std::vector<u64>& events) {
    require(events.size() == node.count,
            "direct leaf event count differs from node");
    require(node.count <= kDirectEventLimit,
            "direct leaf exceeds the frozen event threshold");
    for (std::size_t i = 0; i < events.size(); ++i) {
        const u64 event = events[i];
        require(event >= node.a && event < node.b && event < kCandidate,
                "direct event lies outside E3 minimality domain");
        const u64 cumulative = node.prefix + static_cast<u64>(i + 1);
        bool resolved = false;
        DirectRow direct;
        for (const long precision : kDirectPrecisions) {
            const DiscrepancyResult arb = audit002_e3::arb_discrepancy(
                event, cumulative, state.c6, precision);
            require(dyadic_width_le(arb.li2, -12),
                    "direct Li2 interval exceeds the frozen width bound");
            require(compare_dyadic(arb.discrepancy.lower,
                                   arb.discrepancy.upper) <= 0,
                    "direct Arb discrepancy interval is inverted");
            if (dyadic_gt_zero(arb.discrepancy.lower)) {
                throw std::runtime_error(
                    "HARD STOP: a prior event has certified positive discrepancy at " +
                    std::to_string(event));
            }
            if (dyadic_lt_zero(arb.discrepancy.upper)) {
                const DiscrepancyResult mpfr = audit002_e3::mpfr_discrepancy(
                    event, cumulative, state.c6, precision);
                const bool overlap =
                    interval_overlaps(arb.li2, mpfr.li2) &&
                    interval_overlaps(arb.discrepancy, mpfr.discrepancy);
                require(overlap,
                        "HARD STOP: Arb/MPFR direct intervals are disjoint at " +
                            std::to_string(event));
                direct.leaf_id = node.id;
                direct.event = event;
                direct.cumulative = cumulative;
                direct.precision = precision;
                direct.li2 = arb.li2;
                direct.discrepancy = arb.discrepancy;
                direct.mpfr_overlap = "PASS";
                direct.status = "NEGATIVE";
                state.direct_events.push_back(direct);
                state.crosschecks.push_back(CrossCheckRow{
                    node.id + "-event-" + std::to_string(i + 1), "D6_DIRECT",
                    node.source_block, event, arb.discrepancy, mpfr.discrepancy,
                    "PASS"});
                resolved = true;
                break;
            }
            if (precision == kDirectPrecisions.back()) {
                throw std::runtime_error(
                    "HARD STOP: direct discrepancy remains non-strict at 4096 bits at " +
                    std::to_string(event));
            }
        }
        require(resolved, "direct event was not resolved");
    }
    append_terminal(state, node, "DIRECT_EVENT_LEAF");
}

void process_node(ExecutionState& state, const Node& node,
                  const std::optional<std::vector<u64>>& inherited_events);

Node make_child(ExecutionState& state, const Node& parent, const std::string& id,
                u64 a, u64 b, u64 prefix, const std::vector<u64>& events) {
    const u128 slope = compute_fresh_slope(
        b, state.c6, parent.source_block, "E3_CHILD", state.slope_validations,
        a);
    std::optional<i128> envelope;
    std::optional<u64> argmax;
    for (std::size_t i = 0; i < events.size(); ++i) {
        const i128 current = event_envelope(
            events[i], a, slope, static_cast<u64>(i + 1));
        if (!envelope || current > *envelope) {
            envelope = current;
            argmax = events[i];
        }
    }
    const Node result = make_node(
        id, parent.id, parent.depth + 1, parent.source_block, a, b, prefix,
        static_cast<u64>(events.size()), slope, "PASS_E3_CHILD_ENDPOINT",
        compute_h_lower(a, state.c6), envelope, argmax);
    return result;
}

void split_node(ExecutionState& state, const Node& node,
                const std::vector<u64>& inherited_events) {
    const TargetedEvents rerun = require_fresh_targeted(node);
    require(rerun.events == inherited_events,
            "targeted rerun differs from inherited parent events at " + node.id);
    require(node.b - node.a >= 2, "cannot split a unit interval");
    const u64 mid = node.a + (node.b - node.a) / 2;
    require(node.a < mid && mid < node.b,
            "deterministic midpoint is not interior");
    std::vector<u64> left_events;
    std::vector<u64> right_events;
    for (const u64 event : rerun.events) {
        if (event < mid) {
            left_events.push_back(event);
        } else {
            require(event >= mid && event < node.b,
                    "parent event escaped child ranges");
            right_events.push_back(event);
        }
    }
    const Node left = make_child(state, node, node.id + ".L", node.a, mid,
                                 node.prefix, left_events);
    const Node right = make_child(
        state, node, node.id + ".R", mid, node.b,
        node.prefix + static_cast<u64>(left_events.size()), right_events);
    require(left.a == node.a && left.b == right.a && right.b == node.b,
            "child ranges are not adjacent");
    require(left.count + right.count == node.count,
            "child counts do not sum to parent count");
    require(right.prefix == node.prefix + left.count,
            "right child prefix recurrence failed");
    state.refinements.push_back(RefinementRow{
        node.id,
        node.a,
        node.b,
        node.prefix,
        node.count,
        left.id,
        left.a,
        left.b,
        left.prefix,
        left.count,
        right.id,
        right.a,
        right.b,
        right.prefix,
        right.count,
        "exact integer envelope was not strictly negative; deterministic midpoint split"});
    process_node(state, left, left_events);
    process_node(state, right, right_events);
}

void process_node(ExecutionState& state, const Node& node,
                  const std::optional<std::vector<u64>>& inherited_events) {
    require(node.a < node.b && node.b <= kCandidate,
            "node is outside E3 minimality domain");
    if (node.depth == 0) {
        if (negative_integer(node.combined)) {
            ++state.coarse_accepted_count;
        } else {
            ++state.coarse_unresolved_count;
        }
    }
    if (negative_integer(node.combined)) {
        const bool is_coarse = node.depth == 0;
        append_terminal(state, node,
                        is_coarse ? "ACCEPT_NEGATIVE_BLOCK"
                                  : "ACCEPT_NEGATIVE_LEAF");
        if (is_coarse && node.slope_validated == "PASS_E2_STORED_SLOPE" &&
            node.source_block < state.coarse_used_without_refinement.size()) {
            state.coarse_used_without_refinement[node.source_block] = true;
        }
        return;
    }
    if (node.count <= kDirectEventLimit) {
        const TargetedEvents rerun = require_fresh_targeted(node);
        if (inherited_events) {
            require(rerun.events == *inherited_events,
                    "direct-leaf rerun differs from inherited events at " +
                        node.id);
        }
        evaluate_direct_leaf(state, node, rerun.events);
        return;
    }
    std::vector<u64> events;
    if (inherited_events) {
        events = *inherited_events;
    } else {
        events = enumerate_targeted(node.a, node.b, node.slope_num).events;
    }
    split_node(state, node, events);
}

void append_candidate_clip(ExecutionState& state, const E2Block& block,
                           u64 clipped_count) {
    require(block.id == state.e2_blocks.size() - 1,
            "candidate clip is not the final accepted E2 block");
    require(block.b == kCandidateEnd && block.last && *block.last == kCandidate,
            "accepted E2 final block does not end with the candidate");
    require(block.count == clipped_count + 1,
            "candidate clip did not remove exactly one E2 event");
    state.refinements.push_back(RefinementRow{
        "coarse-" + std::to_string(block.id),
        block.a,
        block.b,
        block.prefix,
        block.count,
        "coarse-" + std::to_string(block.id) + "-clip",
        block.a,
        kCandidate,
        block.prefix,
        clipped_count,
        "CANDIDATE_EXCLUDED",
        kCandidate,
        kCandidateEnd,
        block.prefix + clipped_count,
        1,
        "explicit E3 candidate-exclusion clip; [a through S) is certified and [S through S+1) is outside E3"});
}

std::string make_block_certificate_csv(const ExecutionState& state) {
    std::ostringstream out;
    out << "certificate_id,parent_id,depth,source_coarse_block_id,a,b_exclusive,"
           "prefix_before,pair_count,slope_num,slope_den,slope_validated,"
           "H_lower_num,H_lower_den,envelope_max_num,argmax_p,combined_num,"
           "disposition\n";
    for (const CertificateRow& row : state.certificates) {
        const Node& node = row.node;
        out << node.id << ',' << (node.parent_id.empty() ? "ROOT" : node.parent_id)
            << ',' << node.depth << ',' << node.source_block << ',' << node.a
            << ',' << node.b << ',' << node.prefix << ',' << node.count << ','
            << u128_text(node.slope_num) << ',' << u128_text(kQ) << ','
            << node.slope_validated << ',' << node.h_lower_num << ','
            << u128_text(kQ) << ','
            << (node.envelope ? i128_text(*node.envelope) : "0") << ','
            << (node.argmax ? std::to_string(*node.argmax) : "") << ','
            << node.combined << ',' << row.disposition << '\n';
    }
    return out.str();
}

std::string make_refinements_csv(const ExecutionState& state) {
    std::ostringstream out;
    out << "parent_id,parent_a,parent_b,parent_prefix_before,parent_pair_count,"
           "left_child_id,left_a,left_b,left_prefix_before,left_pair_count,"
           "right_child_id,right_a,right_b,right_prefix_before,right_pair_count,"
           "reason\n";
    for (const RefinementRow& row : state.refinements) {
        out << row.parent_id << ',' << row.parent_a << ',' << row.parent_b << ','
            << row.parent_prefix << ',' << row.parent_count << ',' << row.left_id
            << ',' << row.left_a << ',' << row.left_b << ',' << row.left_prefix
            << ',' << row.left_count << ',' << row.right_id << ',' << row.right_a
            << ',' << row.right_b << ',' << row.right_prefix << ','
            << row.right_count << ',' << row.reason << '\n';
    }
    return out.str();
}

std::string make_direct_csv(const ExecutionState& state) {
    std::ostringstream out;
    out << "leaf_id,p,cumulative_count,arb_precision_bits,li2_lower_num,"
           "li2_lower_exp,li2_upper_num,li2_upper_exp,D_lower_num,D_lower_exp,"
           "D_upper_num,D_upper_exp,mpfr_overlap,status\n";
    for (const DirectRow& row : state.direct_events) {
        out << row.leaf_id << ',' << row.event << ',' << row.cumulative << ','
            << row.precision << ',' << dyadic_csv_num(row.li2.lower) << ','
            << dyadic_csv_exp(row.li2.lower) << ','
            << dyadic_csv_num(row.li2.upper) << ','
            << dyadic_csv_exp(row.li2.upper) << ','
            << dyadic_csv_num(row.discrepancy.lower) << ','
            << dyadic_csv_exp(row.discrepancy.lower) << ','
            << dyadic_csv_num(row.discrepancy.upper) << ','
            << dyadic_csv_exp(row.discrepancy.upper) << ',' << row.mpfr_overlap
            << ',' << row.status << '\n';
    }
    return out.str();
}

std::string make_slope_csv(const ExecutionState& state) {
    std::ostringstream out;
    out << "validation_id,kind,source_coarse_block_id,a,b_exclusive,"
           "stored_slope_num,slope_den,arb_derivative_lower_num,"
           "arb_derivative_lower_exp,stored_contained,used_for_certificate\n";
    for (const SlopeValidation& row : state.slope_validations) {
        out << row.validation_id << ',' << row.kind << ',' << row.source_block
            << ',' << row.a << ',' << row.b << ',' << row.stored_slope_num << ','
            << row.slope_den << ',' << row.derivative_lower.numerator << ','
            << row.derivative_lower.exponent2 << ',' << row.stored_contained
            << ',' << row.used_for_certificate << '\n';
    }
    return out.str();
}

std::string make_crosscheck_csv(const ExecutionState& state) {
    std::ostringstream out;
    out << "sample_id,kind,source_coarse_block_id,x,arb_lower_num,arb_lower_exp,"
           "arb_upper_num,arb_upper_exp,mpfr_lower_num,mpfr_lower_exp,"
           "mpfr_upper_num,mpfr_upper_exp,overlap,status\n";
    for (const CrossCheckRow& row : state.crosschecks) {
        out << row.sample_id << ',' << row.kind << ',' << row.source_block << ','
            << row.x << ',' << row.arb.lower.numerator << ','
            << row.arb.lower.exponent2 << ',' << row.arb.upper.numerator << ','
            << row.arb.upper.exponent2 << ',' << row.mpfr.lower.numerator << ','
            << row.mpfr.lower.exponent2 << ',' << row.mpfr.upper.numerator << ','
            << row.mpfr.upper.exponent2 << ',' << row.overlap << ",PASS\n";
    }
    return out.str();
}

std::string make_manifest_json(const ExecutionState& state,
                               const std::string& e3_source_identity,
                               std::size_t coarse_accepted,
                               std::size_t coarse_unresolved,
                               std::size_t refined_parents,
                               std::size_t refined_children,
                               std::size_t refined_analytic_leaves,
                               std::size_t direct_leaves,
                               const std::optional<DirectRow>& worst_direct) {
    std::size_t analytic_events = 0;
    for (const CertificateRow& row : state.certificates) {
        if (row.disposition != "DIRECT_EVENT_LEAF") {
            analytic_events += row.node.count;
        }
    }
    const u64 prior_count = state.e2_identity.total - 1;
    std::ostringstream out;
    out << "{\n"
        << "  \"schema\": \"audit-002-e3-minimality-v1\",\n"
        << "  \"status\": \"PASS\",\n"
        << "  \"e3_source_fnv1a64\": \"" << e3_source_identity << "\",\n"
        << "  \"e2_source_fnv1a64\": \"" << state.e2_identity.source_identity
        << "\",\n"
        << "  \"e2_parameter_fnv1a64\": \""
        << state.e2_identity.parameter_identity << "\",\n"
        << "  \"e2_tool_versions_fnv1a64\": \""
        << state.e2_identity.tools_identity << "\",\n"
        << "  \"c6_certificate_fnv1a64\": \""
        << state.e2_identity.c6_identity << "\",\n"
        << "  \"c6_lower_numerator\": \"" << state.c6.lower.numerator
        << "\",\n"
        << "  \"c6_lower_exponent2\": \"" << state.c6.lower.exponent2
        << "\",\n"
        << "  \"dependency_identity\": \"primesieve=12.15@4f85384851da23c36c01ec01ef85b5d9d246e556;flint=3.6.0@8d5454b96761fafe4d5a9da76a369a602f500f49;mpfr=4.2.2;gmp=6.3.0\",\n"
        << "  \"Q\": \"" << u128_text(kQ) << "\",\n"
        << "  \"candidate_S\": \"" << kCandidate << "\",\n"
        << "  \"minimality_domain\": {\"lower\": \"2\", \"upper_exclusive\": \""
        << kCandidate << "\"},\n"
        << "  \"e2_final_total_pair_count\": \"" << state.e2_identity.total
        << "\",\n"
        << "  \"prior_event_coverage_count\": \"" << prior_count << "\",\n"
        << "  \"coarse_blocks_total\": \"" << state.e2_blocks.size() << "\",\n"
        << "  \"coarse_blocks_accepted_directly\": \"" << coarse_accepted
        << "\",\n"
        << "  \"coarse_blocks_unresolved\": \"" << coarse_unresolved << "\",\n"
        << "  \"refined_parents\": \"" << refined_parents << "\",\n"
        << "  \"refined_children\": \"" << refined_children << "\",\n"
        << "  \"accepted_refined_analytic_leaves\": \""
        << refined_analytic_leaves << "\",\n"
        << "  \"direct_leaves\": \"" << direct_leaves << "\",\n"
        << "  \"direct_events\": \"" << state.direct_events.size() << "\",\n"
        << "  \"accepted_analytic_events\": \"" << analytic_events << "\",\n"
        << "  \"terminal_certificate_rows\": \"" << state.certificates.size()
        << "\",\n"
        << "  \"deterministic_mpfr_sample_rows\": \""
        << state.crosschecks.size() - state.direct_events.size() << "\",\n"
        << "  \"arb_initial_precision_bits\": \"256\",\n"
        << "  \"arb_precision_schedule\": \"256,512,1024,2048,4096\",\n"
        << "  \"arb_mpfr_overlap\": \"PASS\",\n"
        << "  \"candidate_excluded\": true,\n"
        << "  \"candidate_sign_evaluated\": false,\n"
        << "  \"e4_performed\": false,\n"
        << "  \"e5_performed\": false,\n"
        << "  \"historical_inputs_read\": false,\n"
        << "  \"unresolved_count\": \"0\",\n";
    if (worst_direct) {
        out << "  \"worst_direct_event\": \"" << worst_direct->event
            << "\",\n"
            << "  \"worst_direct_D_upper_num\": \""
            << worst_direct->discrepancy.upper.numerator << "\",\n"
            << "  \"worst_direct_D_upper_exp\": \""
            << worst_direct->discrepancy.upper.exponent2 << "\",\n";
    } else {
        out << "  \"worst_direct_event\": null,\n"
            << "  \"worst_direct_D_upper_num\": null,\n"
            << "  \"worst_direct_D_upper_exp\": null,\n";
    }
    out << "  \"accepted_analytic_event_count_plus_direct_event_count\": \""
        << (analytic_events + state.direct_events.size()) << "\"\n"
        << "}\n";
    return out.str();
}

std::string make_notes(const ExecutionState& state, std::size_t coarse_accepted,
                       std::size_t coarse_unresolved,
                       std::size_t refined_parents,
                       std::size_t refined_analytic_leaves,
                       std::size_t direct_leaves,
                       const std::optional<DirectRow>& worst_direct) {
    std::size_t analytic_events = 0;
    for (const CertificateRow& row : state.certificates) {
        if (row.disposition != "DIRECT_EVENT_LEAF") {
            analytic_events += row.node.count;
        }
    }
    std::ostringstream out;
    out << "# Excluding earlier crossings\n\n"
        << "## Analytic representation\n\n"
        << "For x > 1, F(x) = Ei(log x) - x/log x has derivative "
           "1/log(x)^2. Therefore Li2(x) = F(x) - F(2), evaluated with "
           "exact integer x, Arb log and arb_hypgeom_ei; Li2(2)=0 is handled "
           "as an exact safe anchor.\n\n"
        << "For `H(x)=C6*Li2(x)`, we have `H'(x)=C6/log(x)^2` and "
           "`H''(x)=-2*C6/(x*log(x)^3)<0` for `x>1`. Thus the slope decreases. "
           "Consider a nonempty block `[a,b)` with integer endpoints. "
           "If `m <= H'(b)`, then the jth event satisfies "
           "`H(p_j)-H(a) >= m*(p_j-a)`. For `H_L(a) <= H(a)`, "
           "this gives `D6(p_j) <= N-H_L(a)+j-m*(p_j-a)`.\n\n"
        << "Set `Q=2^64`, `m=M/Q`, `E_j=Q*j-M*(p_j-a)`, "
           "`Emax=max E_j` and `L=floor(Q*H_L(a))`. "
           "Every analytic row satisfies `Q*N-L+Emax<0`. "
           "A nonnegative upper bound calls for a finer test. "
           "It does not determine the sign of the discrepancy.\n\n"
        << "Each `M/Q` is at most the lower endpoint of the "
           "Arb interval for `C6_lower/log(b)^2`. "
           "Since `C6_lower <= C6` and the denominator is positive, "
           "`M/Q` is a lower bound for `H'(b)`. The same calculation "
           "applies at the right endpoint of every smaller block.\n\n"
        << "## Refinement and direct events\n\n"
        << "The final block was explicitly clipped from [a,S+1) to [a,S); "
           "the [S,S+1) child is recorded as candidate-excluded and no sign "
           "was evaluated for S. Every unresolved parent was split at "
           "a+floor((b-a)/2), with exact half-open ownership, targeted "
           "primesieve enumeration, and independent A/B reducers. Leaves with "
           "at most 64 events were checked event-by-event with Arb, increasing "
           "precision through 4096 bits if needed. Each direct D6 upper endpoint "
           "is strictly negative and each Arb/MPFR interval overlaps.\n\n"
        << "## Counts\n\n"
        << "- Coarse blocks settled directly: " << coarse_accepted << "\n"
        << "- Coarse blocks requiring refinement or direct checking: "
        << coarse_unresolved << "\n"
        << "- Refined parents: " << refined_parents << "\n"
        << "- Refined children: " << refined_parents * 2 << "\n"
        << "- Refined analytic leaves: " << refined_analytic_leaves
        << "\n"
        << "- Direct leaves: " << direct_leaves << "\n"
        << "- Direct prior events: " << state.direct_events.size() << "\n"
        << "- Analytic events: " << analytic_events << "\n"
        << "- Complete prior-event coverage: "
        << (analytic_events + state.direct_events.size()) << " = total count - 1\n";
    if (worst_direct) {
        out << "- Largest direct D6 upper endpoint: event " << worst_direct->event
            << ", " << worst_direct->discrepancy.upper.numerator << " * 2^"
            << worst_direct->discrepancy.upper.exponent2 << "\n";
    }
    out << "\nThe result uses the C6 interval and FLINT 3.6.0 / "
           "Arb as primary arithmetic, with an independent MPFR 4.2.2 "
           "directed-rounding Li2/H cross-check. The trusted components are "
           "the stated mathematical identities, pinned primesieve, FLINT, "
           "MPFR, GMP, compiler/runtime, and exact verifier arithmetic.\n\n";
    return out.str();
}

void write_atomic(const fs::path& path, const std::string& contents) {
    fs::create_directories(path.parent_path());
    const fs::path temporary = path.string() + ".tmp";
    {
        std::ofstream output(temporary, std::ios::binary | std::ios::trunc);
        require(output.good(), "cannot open output temporary: " + temporary.string());
        output << contents;
        require(output.good(), "cannot write output: " + temporary.string());
    }
    fs::rename(temporary, path);
}

}  // namespace

int main() {
    try {
        validate_runtime_pins();
        ExecutionState state;
        state.e2_blocks = read_e2_blocks();
        state.e2_identity = read_e2_boundary(state.e2_blocks);
        state.c6 = read_c6();
        validate_input_identities(state.e2_identity, state.c6);
        state.coarse_h_lower.reserve(state.e2_blocks.size());
        state.coarse_used_without_refinement.assign(state.e2_blocks.size(), false);
        for (const E2Block& block : state.e2_blocks) {
            const SlopeValidation validation = validate_e2_slope(block, state.c6);
            state.slope_validations.push_back(validation);
            state.coarse_h_lower.push_back(compute_h_lower(block.a, state.c6));
        }
        run_deterministic_samples(state);

        const E2Block& final_block = state.e2_blocks.back();
        const u128 clipped_slope = compute_fresh_slope(
            kCandidate, state.c6, final_block.id, "E3_CLIPPED_FINAL",
            state.slope_validations, final_block.a);
        const TargetedEvents clipped =
            enumerate_targeted(final_block.a, kCandidate, clipped_slope);
        require(clipped.events.size() + 1 == final_block.count,
                "candidate-excluded final count is not E2 final count minus one");
        require(!clipped.events.empty() && clipped.events.back() < kCandidate,
                "candidate-excluded final targeted events are invalid");
        append_candidate_clip(state, final_block,
                              static_cast<u64>(clipped.events.size()));
        const Node final_node = make_node(
            "coarse-" + std::to_string(final_block.id) + "-clip",
            "coarse-" + std::to_string(final_block.id), 0, final_block.id,
            final_block.a, kCandidate, final_block.prefix,
            static_cast<u64>(clipped.events.size()), clipped_slope,
            "PASS_E3_CLIPPED_RIGHT_ENDPOINT",
            compute_h_lower(final_block.a, state.c6), clipped.envelope,
            clipped.argmax);
        process_node(state, final_node, clipped.events);

        for (std::size_t id = 0; id + 1 < state.e2_blocks.size(); ++id) {
            const E2Block& block = state.e2_blocks[id];
            const Node node = make_node(
                "coarse-" + std::to_string(block.id), "", 0, block.id,
                block.a, block.b, block.prefix, block.count, block.slope_num,
                "PASS_E2_STORED_SLOPE", state.coarse_h_lower[id],
                block.count == 0 ? std::optional<i128>{}
                                 : std::optional<i128>{block.envelope},
                block.argmax);
            process_node(state, node, std::nullopt);
        }

        require(state.certificates.size() > 0,
                "E3 produced no terminal certificate rows");
        for (const CertificateRow& row : state.certificates) {
            if (row.disposition == "ACCEPT_NEGATIVE_BLOCK" ||
                row.disposition == "ACCEPT_NEGATIVE_LEAF") {
                require(negative_integer(row.node.combined),
                        "accepted analytic row is not strictly negative");
            }
        }

        std::size_t refined_analytic_leaves = 0;
        std::size_t direct_leaves = 0;
        for (const CertificateRow& row : state.certificates) {
            if (row.disposition == "ACCEPT_NEGATIVE_LEAF") {
                ++refined_analytic_leaves;
            }
            if (row.disposition == "DIRECT_EVENT_LEAF") {
                ++direct_leaves;
            }
        }
        require(state.coarse_accepted_count + state.coarse_unresolved_count ==
                    state.e2_blocks.size(),
                "coarse disposition count does not cover E2 blocks");
        for (SlopeValidation& validation : state.slope_validations) {
            if (validation.kind == "E2_STORED") {
                validation.used_for_certificate =
                    state.coarse_used_without_refinement[validation.source_block]
                        ? "YES"
                        : "NO";
            }
        }
        const std::optional<DirectRow> worst_direct = [&]() {
            if (state.direct_events.empty()) {
                return std::optional<DirectRow>{};
            }
            DirectRow result = state.direct_events.front();
            for (const DirectRow& row : state.direct_events) {
                if (compare_dyadic(result.discrepancy.upper,
                                   row.discrepancy.upper) < 0) {
                    result = row;
                }
            }
            return std::optional<DirectRow>{result};
        }();

        const std::string e3_source_identity =
            u64_text(fnv1a64(read_file(kE3SourcePath)));
        write_atomic(fs::path(kOutputRoot) / "block_certificate.csv",
                     make_block_certificate_csv(state));
        write_atomic(fs::path(kOutputRoot) / "refinements.csv",
                     make_refinements_csv(state));
        write_atomic(fs::path(kOutputRoot) / "direct_event_intervals.csv",
                     make_direct_csv(state));
        write_atomic(fs::path(kOutputRoot) / "slope_validation.csv",
                     make_slope_csv(state));
        write_atomic(fs::path(kOutputRoot) / "mpfr_crosscheck.csv",
                     make_crosscheck_csv(state));
        write_atomic(fs::path(kOutputRoot) / "minimality_certificate.json",
                     make_manifest_json(
                         state, e3_source_identity,
                         state.coarse_accepted_count,
                         state.coarse_unresolved_count,
                         state.refinements.size() - 1,
                         (state.refinements.size() - 1) * 2,
                         refined_analytic_leaves, direct_leaves, worst_direct));
        write_atomic(fs::path(kReportRoot) / "E3_MINIMALITY_NOTES.md",
                     make_notes(state, state.coarse_accepted_count,
                                state.coarse_unresolved_count,
                                state.refinements.size() - 1,
                                refined_analytic_leaves, direct_leaves,
                                worst_direct));

        std::size_t analytic_events = 0;
        for (const CertificateRow& row : state.certificates) {
            if (row.disposition != "DIRECT_EVENT_LEAF") {
                analytic_events += row.node.count;
            }
        }
        const u64 coverage = analytic_events + state.direct_events.size();
        require(coverage == state.e2_identity.total - 1,
                "E3 coverage count is not accepted E2 total minus one");
        std::cout << "E3_STATUS=PASS\n"
                  << "coarse_blocks_accepted_directly="
                  << state.coarse_accepted_count << '\n'
                  << "coarse_blocks_unresolved="
                  << state.coarse_unresolved_count << '\n'
                  << "refined_parents=" << state.refinements.size() - 1 << '\n'
                  << "refined_children=" << (state.refinements.size() - 1) * 2
                  << '\n'
                  << "accepted_refined_analytic_leaves="
                  << refined_analytic_leaves << '\n'
                  << "direct_leaves=" << direct_leaves << '\n'
                  << "direct_events=" << state.direct_events.size() << '\n'
                  << "prior_event_coverage=" << coverage << '\n'
                  << "arb_mpfr_overlap=PASS\n"
                  << "candidate_excluded=PASS\n"
                  << "unresolved_count=0\n"
                  << "OUTPUTS=PASS\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "E3_STATUS=BLOCKED " << error.what() << '\n';
        return 1;
    }
}
