#include "certify_li2.hpp"

#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include <gmp.h>

namespace {

using audit002_e3::C6Bounds;
using audit002_e3::DiscrepancyResult;
using audit002_e3::Dyadic;
using audit002_e3::Interval;
using audit002_e3::u64;
namespace fs = std::filesystem;

constexpr const char* kBoundaryPath =
    "audit/computational/data/enumeration/final_boundary.json";
constexpr const char* kC6Path =
    "audit/computational/data/C6_CERTIFICATE.json";
constexpr const char* kC6CrosscheckPath =
    "audit/computational/data/C6_CROSSCHECK.json";
constexpr const char* kE3ManifestPath =
    "audit/computational/data/minimality_certificate.json";
constexpr const char* kOutputRoot = "audit/computational/data";
constexpr const char* kReportRoot = "audit/computational";
constexpr long kInitialPrecision = 256;
constexpr long kPrecisionCap = 4096;
const std::vector<long> kPrecisions = {256, 512, 1024, 2048, 4096};

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

std::string read_file(const fs::path& path) {
    std::ifstream input(path, std::ios::binary);
    require(input.good(), "cannot open input: " + path.string());
    std::ostringstream contents;
    contents << input.rdbuf();
    require(input.good() || input.eof(),
            "failed while reading input: " + path.string());
    return contents.str();
}

void write_file(const fs::path& path, const std::string& contents) {
    fs::create_directories(path.parent_path());
    std::ofstream output(path, std::ios::binary | std::ios::trunc);
    require(output.good(), "cannot open output: " + path.string());
    output << contents;
    require(output.good(), "cannot write output: " + path.string());
}

std::string u64_text(u64 value) { return std::to_string(value); }

struct MpzValue {
    mpz_t value;
    MpzValue() { mpz_init(value); }
    ~MpzValue() { mpz_clear(value); }
    MpzValue(const MpzValue&) = delete;
    MpzValue& operator=(const MpzValue&) = delete;
};

std::string fnv1a64_text(std::string_view data) {
    u64 value = 1469598103934665603ULL;
    for (const unsigned char byte : data) {
        value ^= byte;
        value *= 1099511628211ULL;
    }
    return u64_text(value);
}

bool canonical_unsigned_decimal(const std::string& text) {
    if (text.empty() || (text.size() > 1 && text.front() == '0')) {
        return false;
    }
    for (const char digit : text) {
        if (digit < '0' || digit > '9') {
            return false;
        }
    }
    return true;
}

bool canonical_signed_decimal(const std::string& text) {
    if (text.empty()) {
        return false;
    }
    if (text.front() == '-') {
        return canonical_unsigned_decimal(text.substr(1)) && text != "-0";
    }
    return canonical_unsigned_decimal(text);
}

u64 parse_u64(const std::string& text, const std::string& label) {
    require(canonical_unsigned_decimal(text),
            label + " is not a canonical unsigned decimal integer");
    u64 value = 0;
    for (const char digit : text) {
        const u64 add = static_cast<u64>(digit - '0');
        require(value <= (std::numeric_limits<u64>::max() - add) / 10,
                label + " exceeds uint64");
        value = value * 10 + add;
    }
    return value;
}

long parse_long(const std::string& text, const std::string& label) {
    require(canonical_signed_decimal(text),
            label + " is not a canonical signed decimal integer");
    const bool negative = text.front() == '-';
    const std::string magnitude = negative ? text.substr(1) : text;
    u64 value = 0;
    for (const char digit : magnitude) {
        const u64 add = static_cast<u64>(digit - '0');
        require(value <= (std::numeric_limits<u64>::max() - add) / 10,
                label + " exceeds uint64");
        value = value * 10 + add;
    }
    const u64 positive_limit = static_cast<u64>(std::numeric_limits<long>::max());
    const u64 negative_limit = positive_limit + 1;
    if (negative) {
        require(value <= negative_limit, label + " exceeds long");
        if (value == negative_limit) {
            return std::numeric_limits<long>::min();
        }
        return -static_cast<long>(value);
    }
    require(value <= positive_limit, label + " exceeds long");
    return static_cast<long>(value);
}

void set_mpz_decimal(mpz_t target, const std::string& text,
                     const std::string& label) {
    require(canonical_signed_decimal(text),
            label + " is not a canonical signed decimal integer");
    require(mpz_set_str(target, text.c_str(), 10) == 0,
            label + " cannot be parsed as an integer");
}

struct JsonValue {
    enum class Kind { Null, Boolean, Number, String, Object, Array };
    Kind kind = Kind::Null;
    bool boolean = false;
    std::string scalar;
    std::map<std::string, JsonValue> object;
    std::vector<JsonValue> array;
};

class JsonParser {
  public:
    explicit JsonParser(const std::string& input) : input_(input) {}

    JsonValue parse() {
        JsonValue result = parse_value();
        skip_space();
        require(position_ == input_.size(), "JSON has trailing characters");
        return result;
    }

  private:
    const std::string& input_;
    std::size_t position_ = 0;

    void skip_space() {
        while (position_ < input_.size()) {
            const char character = input_[position_];
            if (character != ' ' && character != '\n' && character != '\r' &&
                character != '\t') {
                break;
            }
            ++position_;
        }
    }

    char take() {
        require(position_ < input_.size(), "unexpected end of JSON");
        return input_[position_++];
    }

    void expect(char expected) {
        const char actual = take();
        require(actual == expected, "unexpected JSON punctuation");
    }

    std::string parse_string() {
        expect('"');
        std::string result;
        while (position_ < input_.size()) {
            const char character = take();
            if (character == '"') {
                return result;
            }
            require(static_cast<unsigned char>(character) >= 0x20,
                    "JSON string contains a control character");
            if (character != '\\') {
                result.push_back(character);
                continue;
            }
            const char escaped = take();
            switch (escaped) {
                case '"':
                case '\\':
                case '/':
                    result.push_back(escaped);
                    break;
                case 'b':
                    result.push_back('\b');
                    break;
                case 'f':
                    result.push_back('\f');
                    break;
                case 'n':
                    result.push_back('\n');
                    break;
                case 'r':
                    result.push_back('\r');
                    break;
                case 't':
                    result.push_back('\t');
                    break;
                default:
                    throw std::runtime_error(
                        "unsupported JSON escape in accepted input");
            }
        }
        throw std::runtime_error("unterminated JSON string");
    }

    JsonValue parse_number() {
        const std::size_t start = position_;
        if (position_ < input_.size() && input_[position_] == '-') {
            ++position_;
        }
        require(position_ < input_.size() && input_[position_] >= '0' &&
                    input_[position_] <= '9',
                "invalid JSON number");
        if (input_[position_] == '0') {
            ++position_;
        } else {
            while (position_ < input_.size() && input_[position_] >= '0' &&
                   input_[position_] <= '9') {
                ++position_;
            }
        }
        if (position_ < input_.size() && input_[position_] == '.') {
            ++position_;
            require(position_ < input_.size() && input_[position_] >= '0' &&
                        input_[position_] <= '9',
                    "invalid JSON fraction");
            while (position_ < input_.size() && input_[position_] >= '0' &&
                   input_[position_] <= '9') {
                ++position_;
            }
        }
        if (position_ < input_.size() &&
            (input_[position_] == 'e' || input_[position_] == 'E')) {
            ++position_;
            if (position_ < input_.size() &&
                (input_[position_] == '+' || input_[position_] == '-')) {
                ++position_;
            }
            require(position_ < input_.size() && input_[position_] >= '0' &&
                        input_[position_] <= '9',
                    "invalid JSON exponent");
            while (position_ < input_.size() && input_[position_] >= '0' &&
                   input_[position_] <= '9') {
                ++position_;
            }
        }
        JsonValue result;
        result.kind = JsonValue::Kind::Number;
        result.scalar = input_.substr(start, position_ - start);
        return result;
    }

    JsonValue parse_object() {
        expect('{');
        JsonValue result;
        result.kind = JsonValue::Kind::Object;
        skip_space();
        if (position_ < input_.size() && input_[position_] == '}') {
            ++position_;
            return result;
        }
        while (true) {
            skip_space();
            require(position_ < input_.size() && input_[position_] == '"',
                    "JSON object key is not a string");
            const std::string key = parse_string();
            require(result.object.find(key) == result.object.end(),
                    "duplicate JSON object key");
            skip_space();
            expect(':');
            skip_space();
            result.object.emplace(key, parse_value());
            skip_space();
            const char delimiter = take();
            if (delimiter == '}') {
                return result;
            }
            require(delimiter == ',', "invalid JSON object delimiter");
        }
    }

    JsonValue parse_array() {
        expect('[');
        JsonValue result;
        result.kind = JsonValue::Kind::Array;
        skip_space();
        if (position_ < input_.size() && input_[position_] == ']') {
            ++position_;
            return result;
        }
        while (true) {
            skip_space();
            result.array.push_back(parse_value());
            skip_space();
            const char delimiter = take();
            if (delimiter == ']') {
                return result;
            }
            require(delimiter == ',', "invalid JSON array delimiter");
        }
    }

    JsonValue parse_value() {
        skip_space();
        require(position_ < input_.size(), "missing JSON value");
        const char character = input_[position_];
        if (character == '"') {
            JsonValue result;
            result.kind = JsonValue::Kind::String;
            result.scalar = parse_string();
            return result;
        }
        if (character == '{') {
            return parse_object();
        }
        if (character == '[') {
            return parse_array();
        }
        if (character == 't' && input_.compare(position_, 4, "true") == 0) {
            position_ += 4;
            JsonValue result;
            result.kind = JsonValue::Kind::Boolean;
            result.boolean = true;
            return result;
        }
        if (character == 'f' && input_.compare(position_, 5, "false") == 0) {
            position_ += 5;
            JsonValue result;
            result.kind = JsonValue::Kind::Boolean;
            result.boolean = false;
            return result;
        }
        if (character == 'n' && input_.compare(position_, 4, "null") == 0) {
            position_ += 4;
            return JsonValue{};
        }
        if (character == '-' || (character >= '0' && character <= '9')) {
            return parse_number();
        }
        throw std::runtime_error("invalid JSON value");
    }
};

const JsonValue& path_value(const JsonValue& root,
                            std::initializer_list<const char*> path) {
    const JsonValue* current = &root;
    for (const char* key : path) {
        require(current->kind == JsonValue::Kind::Object,
                "JSON path traverses a non-object");
        const auto found = current->object.find(key);
        require(found != current->object.end(),
                std::string("missing JSON field: ") + key);
        current = &found->second;
    }
    return *current;
}

std::string string_value(const JsonValue& root,
                        std::initializer_list<const char*> path) {
    const JsonValue& value = path_value(root, path);
    require(value.kind == JsonValue::Kind::String,
            "JSON field is not a string");
    return value.scalar;
}

bool boolean_value(const JsonValue& root,
                  std::initializer_list<const char*> path) {
    const JsonValue& value = path_value(root, path);
    require(value.kind == JsonValue::Kind::Boolean,
            "JSON field is not a boolean");
    return value.boolean;
}

std::string json_quote(const std::string& value) {
    std::string result = "\"";
    for (const char character : value) {
        if (character == '\\' || character == '"') {
            result.push_back('\\');
        }
        result.push_back(character);
    }
    result.push_back('"');
    return result;
}

struct BoundaryInput {
    u64 previous_lower = 0;
    u64 previous_count = 0;
    u64 candidate_lower = 0;
    u64 candidate_count = 0;
    u64 final_total = 0;
    std::string c6_identity;
};

struct AcceptedInputs {
    BoundaryInput boundary;
    C6Bounds c6;
    std::string c6_certificate_hash;
    std::string c6_crosscheck_hash;
    std::string final_boundary_hash;
    std::string e3_manifest_hash;
};

Dyadic read_dyadic(const JsonValue& root,
                   std::initializer_list<const char*> path,
                   const std::string& label) {
    Dyadic result;
    const JsonValue& object = path_value(root, path);
    require(object.kind == JsonValue::Kind::Object,
            label + " is not an object");
    const auto numerator = object.object.find("numerator");
    const auto exponent = object.object.find("exponent2");
    require(numerator != object.object.end() &&
                numerator->second.kind == JsonValue::Kind::String,
            label + " numerator is not a string");
    require(exponent != object.object.end() &&
                exponent->second.kind == JsonValue::Kind::String,
            label + " exponent is not a string");
    result.numerator = numerator->second.scalar;
    result.exponent2 = parse_long(exponent->second.scalar, label + " exponent");
    require(canonical_signed_decimal(result.numerator),
            label + " numerator is not canonical");
    return result;
}

int compare_dyadic(const Dyadic& left, const Dyadic& right) {
    MpzValue left_number;
    MpzValue right_number;
    set_mpz_decimal(left_number.value, left.numerator,
                    "left dyadic numerator");
    set_mpz_decimal(right_number.value, right.numerator,
                    "right dyadic numerator");
    if (left.exponent2 == right.exponent2) {
        return mpz_cmp(left_number.value, right_number.value);
    }
    if (left.exponent2 > right.exponent2) {
        const std::uintmax_t left_exponent =
            static_cast<std::uintmax_t>(left.exponent2);
        const std::uintmax_t right_exponent =
            static_cast<std::uintmax_t>(right.exponent2);
        const mp_bitcnt_t shift = static_cast<mp_bitcnt_t>(
            left_exponent - right_exponent);
        MpzValue scaled_left;
        mpz_mul_2exp(scaled_left.value, left_number.value, shift);
        return mpz_cmp(scaled_left.value, right_number.value);
    }
    const std::uintmax_t left_exponent =
        static_cast<std::uintmax_t>(left.exponent2);
    const std::uintmax_t right_exponent =
        static_cast<std::uintmax_t>(right.exponent2);
    const mp_bitcnt_t shift = static_cast<mp_bitcnt_t>(
        right_exponent - left_exponent);
    MpzValue scaled_right;
    mpz_mul_2exp(scaled_right.value, right_number.value, shift);
    return mpz_cmp(left_number.value, scaled_right.value);
}

bool interval_overlaps(const Interval& left, const Interval& right) {
    return compare_dyadic(left.lower, right.upper) <= 0 &&
           compare_dyadic(right.lower, left.upper) <= 0;
}

void require_ordered(const Interval& interval, const std::string& label) {
    require(compare_dyadic(interval.lower, interval.upper) <= 0,
            label + " interval is inverted");
}

bool dyadic_lt_zero(const Dyadic& value) {
    return compare_dyadic(value, Dyadic{"0", 0}) < 0;
}

bool dyadic_gt_zero(const Dyadic& value) {
    return compare_dyadic(value, Dyadic{"0", 0}) > 0;
}

u64 floor_sqrt_exact(u64 n) {
    require(n > 0, "floor square root input must be positive");
    require(n < std::numeric_limits<u64>::max(),
            "floor square root input is too large for checked successor");
    u64 low = 0;
    u64 high = n + 1;
    while (low + 1 < high) {
        const u64 middle = low + (high - low) / 2;
        if (middle == 0 || middle <= n / middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    const u64 root = low;
    require(root <= n / root, "floor square root lower property failed");
    require(root + 1 > n / (root + 1),
            "floor square root upper property failed");
    return root;
}

struct PrimeScan {
    u64 n = 0;
    u64 floor_sqrt = 0;
    u64 final_tested_d = 0;
    u64 divisor_test_count = 0;
    std::optional<u64> first_divisor;
    bool prime = false;
};

PrimeScan trial_division(u64 n) {
    require(n > 1, "trial division input must exceed one");
    PrimeScan result;
    result.n = n;
    result.floor_sqrt = floor_sqrt_exact(n);
    require(result.floor_sqrt >= 2,
            "boundary/local input has no required divisor-test range");
    for (u64 divisor = 2;; ++divisor) {
        require(divisor <= result.floor_sqrt,
                "trial division terminated before floor square root");
        ++result.divisor_test_count;
        result.final_tested_d = divisor;
        if (n % divisor == 0) {
            result.first_divisor = divisor;
            result.prime = false;
            return result;
        }
        if (divisor == result.floor_sqrt) {
            result.prime = true;
            require(!result.first_divisor.has_value(),
                    "prime scan has a divisor");
            require(result.final_tested_d == result.floor_sqrt,
                    "prime scan did not reach floor square root");
            require(result.divisor_test_count == result.floor_sqrt - 1,
                    "prime scan divisor count is inconsistent");
            return result;
        }
    }
}

AcceptedInputs read_accepted_inputs(const fs::path& root) {
    const fs::path boundary_path = root / kBoundaryPath;
    const fs::path c6_path = root / kC6Path;
    const fs::path c6_crosscheck_path = root / kC6CrosscheckPath;
    const fs::path e3_path = root / kE3ManifestPath;
    const std::string boundary_text = read_file(boundary_path);
    const std::string c6_text = read_file(c6_path);
    const std::string c6_crosscheck_text = read_file(c6_crosscheck_path);
    const std::string e3_text = read_file(e3_path);
    const JsonValue boundary = JsonParser(boundary_text).parse();
    const JsonValue c6 = JsonParser(c6_text).parse();
    const JsonValue c6_crosscheck = JsonParser(c6_crosscheck_text).parse();
    const JsonValue e3 = JsonParser(e3_text).parse();

    require(string_value(boundary, {"schema"}) ==
                "audit-002-e2-final-boundary-v1",
            "accepted E2 boundary schema mismatch");
    require(string_value(boundary, {"status"}) == "PASS",
            "accepted E2 boundary is not PASS");
    require(string_value(c6, {"schema"}) ==
                "audit-002-e1-c6-certificate-v1",
            "accepted E1 C6 schema mismatch");
    require(string_value(c6, {"status"}) == "PASS",
            "accepted E1 C6 is not PASS");
    require(string_value(c6, {"normalization"}) == "C6 = 4 * Ctp",
            "accepted E1 C6 normalization mismatch");
    require(boolean_value(c6, {"width_le_2^-40"}),
            "accepted E1 C6 width flag is false");
    require(string_value(c6_crosscheck, {"schema"}) ==
                "audit-002-e1-c6-crosscheck-v1",
            "accepted E1 cross-check schema mismatch");
    require(string_value(c6_crosscheck, {"status"}) == "PASS",
            "accepted E1 cross-check is not PASS");
    require(string_value(c6_crosscheck, {"normalization"}) ==
                "C6 = 4 * Ctp",
            "accepted E1 cross-check normalization mismatch");
    require(boolean_value(c6_crosscheck, {"overlap_with_arb"}),
            "accepted E1 cross-check overlap is false");
    require(string_value(e3, {"schema"}) ==
                "audit-002-e3-minimality-v1",
            "accepted E3 manifest schema mismatch");
    require(string_value(e3, {"status"}) == "PASS",
            "accepted E3 manifest is not PASS");
    require(!boolean_value(e3, {"e4_performed"}),
            "accepted E3 reports E4 already performed");
    require(!boolean_value(e3, {"e5_performed"}),
            "accepted E3 reports E5 already performed");
    require(!boolean_value(e3, {"historical_inputs_read"}),
            "accepted E3 reports historical input consumption");
    require(string_value(e3, {"unresolved_count"}) == "0",
            "accepted E3 reports unresolved work");

    AcceptedInputs result;
    result.boundary.previous_lower = parse_u64(
        string_value(boundary, {"previous_global_lower_member"}),
        "E2 previous lower member");
    result.boundary.previous_count = parse_u64(
        string_value(boundary, {"previous_global_cumulative_count"}),
        "E2 previous cumulative count");
    result.boundary.candidate_lower = parse_u64(
        string_value(boundary, {"last_global_lower_member"}),
        "E2 candidate lower member");
    result.boundary.candidate_count = parse_u64(
        string_value(boundary, {"last_global_cumulative_count"}),
        "E2 candidate cumulative count");
    result.boundary.final_total = parse_u64(
        string_value(boundary, {"final_total_pair_count"}),
        "E2 final total pair count");
    result.boundary.c6_identity = string_value(
        boundary, {"source_parameter_identity", "c6_certificate_fnv1a64"});
    require(result.boundary.candidate_count == result.boundary.final_total,
            "E2 candidate count differs from final total");
    require(result.boundary.previous_count + 1 == result.boundary.candidate_count,
            "E2 preceding/candidate counts do not differ by one");
    require(result.boundary.previous_lower < result.boundary.candidate_lower,
            "E2 preceding/candidate lower members are not ordered");
    require(result.boundary.candidate_lower <
                std::numeric_limits<u64>::max(),
            "E2 candidate successor overflows uint64");
    require(result.boundary.previous_count <
                std::numeric_limits<u64>::max(),
            "E2 preceding count successor overflows uint64");
    const u64 domain_lower = parse_u64(
        string_value(boundary, {"domain", "lower"}), "E2 domain lower");
    const u64 domain_upper = parse_u64(
        string_value(boundary, {"domain", "upper_exclusive"}),
        "E2 domain upper");
    require(domain_lower == 2 && domain_upper == result.boundary.candidate_lower + 1,
            "E2 domain does not end at the candidate event");

    const u64 e3_candidate = parse_u64(string_value(e3, {"candidate_S"}),
                                       "E3 candidate_S");
    const u64 e3_prior_count = parse_u64(
        string_value(e3, {"prior_event_coverage_count"}),
        "E3 prior_event_coverage_count");
    require(e3_candidate == result.boundary.candidate_lower,
            "E3 candidate_S differs from accepted E2 candidate");
    require(e3_prior_count == result.boundary.previous_count,
            "E3 prior coverage differs from accepted E2 preceding count");

    result.c6.lower = read_dyadic(c6, {"C6_enclosure", "lower"},
                                  "accepted C6 lower endpoint");
    result.c6.upper = read_dyadic(c6, {"C6_enclosure", "upper"},
                                  "accepted C6 upper endpoint");
    require(compare_dyadic(result.c6.lower, result.c6.upper) <= 0,
            "accepted C6 interval is inverted");
    require(dyadic_gt_zero(result.c6.lower),
            "accepted C6 lower endpoint is not positive");
    const Dyadic e2_c6_lower = read_dyadic(
        boundary, {"source_parameter_identity", "c6_lower_endpoint"},
        "E2 C6 lower identity");
    require(compare_dyadic(e2_c6_lower, result.c6.lower) == 0,
            "E2 C6 lower identity differs from accepted E1");

    result.c6_certificate_hash = fnv1a64_text(c6_text);
    result.c6_crosscheck_hash = fnv1a64_text(c6_crosscheck_text);
    result.final_boundary_hash = fnv1a64_text(boundary_text);
    result.e3_manifest_hash = fnv1a64_text(e3_text);
    require(result.c6_certificate_hash == result.boundary.c6_identity,
            "E2 C6 certificate identity hash mismatch");
    require(string_value(e3, {"c6_certificate_fnv1a64"}) ==
                result.c6_certificate_hash,
            "E3 C6 certificate identity hash mismatch");
    return result;
}

std::string optional_u64(const std::optional<u64>& value) {
    return value.has_value() ? u64_text(*value) : std::string();
}

std::string make_primality_csv(
    const std::vector<std::pair<std::string, PrimeScan>>& rows) {
    std::ostringstream output;
    output << "role,n,floor_sqrt,first_tested_d,final_tested_d,"
              "divisor_test_count,first_divisor,status\n";
    for (const auto& [role, row] : rows) {
        require(row.prime, "cannot export a composite boundary integer");
        output << role << ',' << row.n << ',' << row.floor_sqrt << ",2,"
               << row.final_tested_d << ',' << row.divisor_test_count << ','
               << optional_u64(row.first_divisor) << ",PRIME\n";
    }
    return output.str();
}

struct LocalRow {
    u64 p = 0;
    PrimeScan p_scan;
    u64 p_plus_6 = 0;
    std::optional<PrimeScan> p_plus_6_scan;
    std::string reason;
};

std::vector<LocalRow> check_local_adjacency(u64 previous, u64 candidate) {
    require(previous + 1 < candidate,
            "local adjacency interval is empty or inverted");
    std::vector<LocalRow> rows;
    for (u64 p = previous + 1; p < candidate; ++p) {
        LocalRow row;
        row.p = p;
        row.p_scan = trial_division(p);
        require(p <= std::numeric_limits<u64>::max() - 6,
                "local p+6 overflows uint64");
        row.p_plus_6 = p + 6;
        if (!row.p_scan.prime) {
            row.reason = "P_COMPOSITE";
        } else {
            row.p_plus_6_scan = trial_division(row.p_plus_6);
            if (row.p_plus_6_scan->prime) {
                throw std::runtime_error(
                    "strict-interior gap-6 pair found at p=" + u64_text(p));
            }
            row.reason = "P_PLUS_6_COMPOSITE";
        }
        rows.push_back(std::move(row));
    }
    require(rows.size() == candidate - previous - 1,
            "local adjacency row count is inconsistent");
    return rows;
}

std::string make_local_csv(const std::vector<LocalRow>& rows) {
    std::ostringstream output;
    output << "p,p_status,p_first_divisor,p_plus_6,p_plus_6_status,"
              "p_plus_6_first_divisor,pair6,reason\n";
    for (const LocalRow& row : rows) {
        output << row.p << ',' << (row.p_scan.prime ? "PRIME" : "COMPOSITE")
               << ',' << optional_u64(row.p_scan.first_divisor) << ','
               << row.p_plus_6 << ',';
        if (!row.p_plus_6_scan.has_value()) {
            output << "NOT_TESTED,,";
        } else {
            output << (row.p_plus_6_scan->prime ? "PRIME" : "COMPOSITE")
                   << ',' << optional_u64(row.p_plus_6_scan->first_divisor)
                   << ',';
        }
        output << "false," << row.reason << '\n';
    }
    return output.str();
}

struct DiscrepancyRow {
    std::string role;
    u64 event = 0;
    u64 cumulative_count = 0;
    long precision = 0;
    DiscrepancyResult arb;
    DiscrepancyResult mpfr;
    std::string required_sign;
};

DiscrepancyRow certify_discrepancy(const std::string& role, u64 event,
                                   u64 cumulative_count,
                                   const C6Bounds& c6) {
    const bool predecessor = role == "PREVIOUS";
    const bool candidate = role == "CANDIDATE";
    require(predecessor || candidate, "unknown discrepancy role");
    DiscrepancyRow result;
    result.role = role;
    result.event = event;
    result.cumulative_count = cumulative_count;
    result.required_sign = predecessor ? "STRICT_NEGATIVE" : "STRICT_POSITIVE";
    for (const long precision : kPrecisions) {
        const DiscrepancyResult arb =
            audit002_e3::arb_discrepancy(event, cumulative_count, c6, precision);
        const DiscrepancyResult mpfr =
            audit002_e3::mpfr_discrepancy(event, cumulative_count, c6, precision);
        require_ordered(arb.li2, role + " Arb Li2");
        require_ordered(arb.discrepancy, role + " Arb discrepancy");
        require_ordered(mpfr.li2, role + " MPFR Li2");
        require_ordered(mpfr.discrepancy, role + " MPFR discrepancy");
        require(interval_overlaps(arb.li2, mpfr.li2),
                role + " Arb/MPFR Li2 intervals are disjoint");
        require(interval_overlaps(arb.discrepancy, mpfr.discrepancy),
                role + " Arb/MPFR discrepancy intervals are disjoint");

        const bool strict_sign = predecessor
                                     ? dyadic_lt_zero(arb.discrepancy.upper)
                                     : dyadic_gt_zero(arb.discrepancy.lower);
        if (!strict_sign) {
            const bool falsified = predecessor
                                       ? dyadic_gt_zero(arb.discrepancy.lower)
                                       : !dyadic_gt_zero(arb.discrepancy.upper);
            require(!falsified,
                    role + " required discrepancy sign is falsified");
            require(precision != kPrecisionCap,
                    role + " discrepancy sign is unresolved at 4096 bits");
            continue;
        }
        result.precision = precision;
        result.arb = arb;
        result.mpfr = mpfr;
        return result;
    }
    throw std::runtime_error(role + " discrepancy did not certify");
}

std::string dyadic_csv_num(const Dyadic& value) { return value.numerator; }

std::string dyadic_csv_exp(const Dyadic& value) {
    return std::to_string(value.exponent2);
}

std::string make_discrepancy_csv(const std::vector<DiscrepancyRow>& rows) {
    std::ostringstream output;
    output << "role,p,cumulative_count,arb_precision_bits,li2_lower_num,"
              "li2_lower_exp,li2_upper_num,li2_upper_exp,D_lower_num,"
              "D_lower_exp,D_upper_num,D_upper_exp,required_sign,sign_pass,"
              "mpfr_li2_lower_num,mpfr_li2_lower_exp,mpfr_li2_upper_num,"
              "mpfr_li2_upper_exp,mpfr_D_lower_num,mpfr_D_lower_exp,"
              "mpfr_D_upper_num,mpfr_D_upper_exp,mpfr_overlap,status\n";
    for (const DiscrepancyRow& row : rows) {
        output << row.role << ',' << row.event << ',' << row.cumulative_count
               << ',' << row.precision << ',' << dyadic_csv_num(row.arb.li2.lower)
               << ',' << dyadic_csv_exp(row.arb.li2.lower) << ','
               << dyadic_csv_num(row.arb.li2.upper) << ','
               << dyadic_csv_exp(row.arb.li2.upper) << ','
               << dyadic_csv_num(row.arb.discrepancy.lower) << ','
               << dyadic_csv_exp(row.arb.discrepancy.lower) << ','
               << dyadic_csv_num(row.arb.discrepancy.upper) << ','
               << dyadic_csv_exp(row.arb.discrepancy.upper) << ','
               << row.required_sign << ",PASS," << dyadic_csv_num(row.mpfr.li2.lower)
               << ',' << dyadic_csv_exp(row.mpfr.li2.lower) << ','
               << dyadic_csv_num(row.mpfr.li2.upper) << ','
               << dyadic_csv_exp(row.mpfr.li2.upper) << ','
               << dyadic_csv_num(row.mpfr.discrepancy.lower) << ','
               << dyadic_csv_exp(row.mpfr.discrepancy.lower) << ','
               << dyadic_csv_num(row.mpfr.discrepancy.upper) << ','
               << dyadic_csv_exp(row.mpfr.discrepancy.upper) << ",PASS,PASS\n";
    }
    return output.str();
}

std::string dyadic_text(const Dyadic& value) {
    return value.numerator + " * 2^" + std::to_string(value.exponent2);
}

std::string interval_text(const Interval& value) {
    return "[" + dyadic_text(value.lower) + ", " + dyadic_text(value.upper) + "]";
}

std::string make_notes(const AcceptedInputs& inputs,
                       const std::vector<std::pair<std::string, PrimeScan>>& primes,
                       const std::vector<LocalRow>& local,
                       const std::vector<DiscrepancyRow>& discrepancies) {
    const DiscrepancyRow& previous = discrepancies.at(0);
    const DiscrepancyRow& candidate = discrepancies.at(1);
    const PrimeScan& previous_lower = primes.at(0).second;
    const PrimeScan& previous_upper = primes.at(1).second;
    const PrimeScan& candidate_lower = primes.at(2).second;
    const PrimeScan& candidate_upper = primes.at(3).second;
    std::ostringstream output;
    output << "# The last two prime pairs\n\n"
           << "## The count\n\n"
           << "The file "
              "`final_boundary.json` gives "
              "the cumulative counts `"
           << inputs.boundary.previous_count << "` at `"
           << inputs.boundary.previous_lower << "` and `"
           << inputs.boundary.candidate_count << "` at `"
           << inputs.boundary.candidate_lower << "`; the candidate count equals "
              "the final total and is exactly one greater than the preceding "
              "count. The interval calculation matches `candidate_S` with the candidate "
              "lower member and prior coverage with the preceding count.\n\n"
           << "The four boundary integers are:\n\n"
           << "- preceding lower: `" << previous_lower.n << "`\n"
           << "- preceding upper: `" << previous_upper.n << "`\n"
           << "- candidate lower: `" << candidate_lower.n << "`\n"
           << "- candidate upper: `" << candidate_upper.n << "`\n\n"
           << "## Primality and adjacency\n\n"
           << "The elementary theorem used is: if an integer `n > 1` is "
              "composite, it has a divisor `d` with `2 <= d <= floor(sqrt(n))`. "
              "Each boundary integer was therefore tested for divisibility by "
              "every integer in that inclusive range. `floor(sqrt(n))` was "
              "computed with integer arithmetic and checked by the two exact "
              "division-based inequalities recorded by the verifier. No "
              "prime-only divisor list or probabilistic test was used.\n\n"
           << "The strict open interval checked for local adjacency is `("
           << inputs.boundary.previous_lower << ", "
           << inputs.boundary.candidate_lower << ")`, containing `"
           << local.size()
           << "` tested lower members. A direct trial-division check found zero "
              "intervening `Pair_6(p)` events. The enumeration provides the "
              "global cumulative counts.\n\n"
           << "## Direct discrepancies\n\n"
           << "For `H(p) = C6 * Li2(p)`, the positive interval orientation was "
              "`H(p) in [Clo*Llo, Chi*Lhi]`, hence `D6(p) in "
              "[N-Chi*Lhi, N-Clo*Llo]`. The C6 enclosure was "
              "consumed exactly. The preceding Arb discrepancy interval is `"
           << interval_text(previous.arb.discrepancy)
           << "` and the candidate Arb discrepancy interval is `"
           << interval_text(candidate.arb.discrepancy) << "`.\n\n"
           << "The preceding upper endpoint is strictly negative and the "
              "candidate lower endpoint is strictly positive. Arb certified both signs at "
           << previous.precision
           << " bits. Each corresponding Li2 and discrepancy "
              "interval overlaps its independently directed-rounded MPFR "
              "interval.\n\n"
           << "## Interval arithmetic\n\n"
           << "Arb from FLINT 3.6.0 is the arithmetic library for these "
              "direct intervals. MPFR 4.2.2 is an independent arithmetic "
              "cross-check; intervals were not averaged or intersected. Exact "
              "integer arithmetic, the elementary primality criterion, the "
              "integral calculation, FLINT/Arb, MPFR/GMP, and "
              "the compiler/runtime are within the stated trust boundary. The "
              "CSV/JSON files are checked by the "
              "float-free Python verifier.\n\n";
    return output.str();
}

std::string make_manifest(const AcceptedInputs& inputs,
                          const std::vector<std::pair<std::string, PrimeScan>>& primes,
                          const std::vector<LocalRow>& local,
                          const std::vector<DiscrepancyRow>& discrepancies) {
    const u64 previous = inputs.boundary.previous_lower;
    const u64 candidate = inputs.boundary.candidate_lower;
    const DiscrepancyRow& previous_discrepancy = discrepancies.at(0);
    const DiscrepancyRow& candidate_discrepancy = discrepancies.at(1);
    std::ostringstream output;
    output << "{\n"
           << "  \"schema\": \"audit-002-e4-boundary-v1\",\n"
           << "  \"status\": \"PASS\",\n"
           << "  \"accepted_e1\": {\n"
           << "    \"c6_certificate_fnv1a64\": "
           << json_quote(inputs.c6_certificate_hash) << ",\n"
           << "    \"c6_crosscheck_fnv1a64\": "
           << json_quote(inputs.c6_crosscheck_hash) << ",\n"
           << "    \"c6_lower\": {\"numerator\": "
           << json_quote(inputs.c6.lower.numerator)
           << ", \"exponent2\": " << json_quote(dyadic_csv_exp(inputs.c6.lower))
           << "},\n"
           << "    \"c6_upper\": {\"numerator\": "
           << json_quote(inputs.c6.upper.numerator)
           << ", \"exponent2\": " << json_quote(dyadic_csv_exp(inputs.c6.upper))
           << "}\n"
           << "  },\n"
           << "  \"accepted_e2\": {\n"
           << "    \"final_boundary_fnv1a64\": "
           << json_quote(inputs.final_boundary_hash) << ",\n"
           << "    \"final_boundary_schema\": "
           << json_quote("audit-002-e2-final-boundary-v1") << ",\n"
           << "    \"previous_global_lower_member\": "
           << json_quote(u64_text(previous)) << ",\n"
           << "    \"previous_global_cumulative_count\": "
           << json_quote(u64_text(inputs.boundary.previous_count)) << ",\n"
           << "    \"last_global_lower_member\": "
           << json_quote(u64_text(candidate)) << ",\n"
           << "    \"last_global_cumulative_count\": "
           << json_quote(u64_text(inputs.boundary.candidate_count)) << ",\n"
           << "    \"final_total_pair_count\": "
           << json_quote(u64_text(inputs.boundary.final_total)) << "\n"
           << "  },\n"
           << "  \"accepted_e3\": {\n"
           << "    \"manifest_fnv1a64\": "
           << json_quote(inputs.e3_manifest_hash) << ",\n"
           << "    \"manifest_schema\": "
           << json_quote("audit-002-e3-minimality-v1") << ",\n"
           << "    \"candidate_S\": " << json_quote(u64_text(candidate)) << ",\n"
           << "    \"prior_event_coverage_count\": "
           << json_quote(u64_text(inputs.boundary.previous_count)) << "\n"
           << "  },\n"
           << "  \"boundary_values\": {\n"
           << "    \"previous_lower\": " << json_quote(u64_text(previous)) << ",\n"
           << "    \"previous_upper\": "
           << json_quote(u64_text(previous + 6)) << ",\n"
           << "    \"candidate_lower\": " << json_quote(u64_text(candidate)) << ",\n"
           << "    \"candidate_upper\": "
           << json_quote(u64_text(candidate + 6)) << "\n"
           << "  },\n"
           << "  \"four_prime_pass\": true,\n"
           << "  \"local_adjacency\": {\n"
           << "    \"lower_exclusive\": " << json_quote(u64_text(previous)) << ",\n"
           << "    \"upper_exclusive\": " << json_quote(u64_text(candidate)) << ",\n"
           << "    \"tested_lower_member_count\": "
           << json_quote(u64_text(static_cast<u64>(local.size()))) << ",\n"
           << "    \"intervening_pair6_count\": \"0\",\n"
           << "    \"pass\": true\n"
           << "  },\n"
           << "  \"boundary_discrepancy\": {\n"
           << "    \"predecessor_strict_negative\": true,\n"
           << "    \"candidate_strict_positive\": true,\n"
           << "    \"arb_precision_bits\": "
           << json_quote(std::to_string(previous_discrepancy.precision)) << ",\n"
           << "    \"arb_mpfr_overlap\": true,\n"
           << "    \"predecessor_arb_D\": {\"lower_num\": "
           << json_quote(previous_discrepancy.arb.discrepancy.lower.numerator)
           << ", \"lower_exp\": "
           << json_quote(dyadic_csv_exp(previous_discrepancy.arb.discrepancy.lower))
           << ", \"upper_num\": "
           << json_quote(previous_discrepancy.arb.discrepancy.upper.numerator)
           << ", \"upper_exp\": "
           << json_quote(dyadic_csv_exp(previous_discrepancy.arb.discrepancy.upper))
           << "},\n"
           << "    \"candidate_arb_D\": {\"lower_num\": "
           << json_quote(candidate_discrepancy.arb.discrepancy.lower.numerator)
           << ", \"lower_exp\": "
           << json_quote(dyadic_csv_exp(candidate_discrepancy.arb.discrepancy.lower))
           << ", \"upper_num\": "
           << json_quote(candidate_discrepancy.arb.discrepancy.upper.numerator)
           << ", \"upper_exp\": "
           << json_quote(dyadic_csv_exp(candidate_discrepancy.arb.discrepancy.upper))
           << "}\n"
           << "  },\n"
           << "  \"boundary_prime_scan_rows\": \"4\",\n"
           << "  \"historical_inputs_read\": false,\n"
           << "  \"e5_performed\": false,\n"
           << "  \"unresolved_count\": \"0\"\n"
           << "}\n";
    for (const auto& row : primes) {
        require(row.second.prime, "manifest cannot report a composite boundary");
    }
    return output.str();
}

struct Arguments {
    fs::path root = ".";
};

Arguments parse_arguments(int argc, char** argv) {
    Arguments result;
    for (int index = 1; index < argc; ++index) {
        const std::string argument = argv[index];
        require(index + 1 < argc || argument == "--help",
                "missing argument value");
        if (argument == "--root") {
            result.root = argv[++index];
        } else if (argument == "--help") {
            std::cout << "certify_boundary --root PATH\n";
            std::exit(0);
        } else {
            throw std::runtime_error("unknown argument: " + argument);
        }
    }
    return result;
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const Arguments arguments = parse_arguments(argc, argv);
        const AcceptedInputs inputs = read_accepted_inputs(arguments.root);
        require(inputs.boundary.previous_lower <=
                    std::numeric_limits<u64>::max() - 6 &&
                    inputs.boundary.candidate_lower <=
                        std::numeric_limits<u64>::max() - 6,
                "boundary plus-six value overflows uint64");
        const u64 previous_upper = inputs.boundary.previous_lower + 6;
        const u64 candidate_upper = inputs.boundary.candidate_lower + 6;
        const std::vector<std::pair<std::string, u64>> boundary_values = {
            {"PREVIOUS_LOWER", inputs.boundary.previous_lower},
            {"PREVIOUS_UPPER", previous_upper},
            {"CANDIDATE_LOWER", inputs.boundary.candidate_lower},
            {"CANDIDATE_UPPER", candidate_upper},
        };
        std::vector<std::pair<std::string, PrimeScan>> prime_rows;
        for (const auto& [role, value] : boundary_values) {
            PrimeScan scan = trial_division(value);
            require(scan.prime, role + " is composite");
            require(scan.final_tested_d == scan.floor_sqrt,
                    role + " did not exhaust floor square root");
            require(scan.divisor_test_count == scan.floor_sqrt - 1,
                    role + " divisor test count is inconsistent");
            require(!scan.first_divisor.has_value(),
                    role + " unexpectedly has a divisor");
            prime_rows.emplace_back(role, std::move(scan));
        }

        const std::vector<LocalRow> local = check_local_adjacency(
            inputs.boundary.previous_lower, inputs.boundary.candidate_lower);
        std::vector<DiscrepancyRow> discrepancies;
        discrepancies.push_back(certify_discrepancy(
            "PREVIOUS", inputs.boundary.previous_lower,
            inputs.boundary.previous_count, inputs.c6));
        discrepancies.push_back(certify_discrepancy(
            "CANDIDATE", inputs.boundary.candidate_lower,
            inputs.boundary.candidate_count, inputs.c6));
        require(discrepancies[0].precision == discrepancies[1].precision,
                "boundary events used different final precisions");
        require(discrepancies[0].precision >= kInitialPrecision &&
                    discrepancies[0].precision <= kPrecisionCap,
                "boundary precision is outside the deterministic schedule");
        require(dyadic_lt_zero(discrepancies[0].arb.discrepancy.upper),
                "preceding discrepancy is not strictly negative");
        require(dyadic_gt_zero(discrepancies[1].arb.discrepancy.lower),
                "candidate discrepancy is not strictly positive");

        const fs::path output_root = arguments.root / kOutputRoot;
        write_file(output_root / "boundary_primality.csv",
                   make_primality_csv(prime_rows));
        write_file(output_root / "local_adjacency.csv", make_local_csv(local));
        write_file(output_root / "boundary_discrepancy.csv",
                   make_discrepancy_csv(discrepancies));
        write_file(output_root / "boundary_certificate.json",
                   make_manifest(inputs, prime_rows, local, discrepancies));
        write_file(arguments.root / kReportRoot / "E4_BOUNDARY_NOTES.md",
                   make_notes(inputs, prime_rows, local, discrepancies));

        std::cout << "E4_STATUS=PASS\n"
                  << "previous_lower=" << inputs.boundary.previous_lower << '\n'
                  << "previous_count=" << inputs.boundary.previous_count << '\n'
                  << "candidate_lower=" << inputs.boundary.candidate_lower << '\n'
                  << "candidate_count=" << inputs.boundary.candidate_count << '\n'
                  << "four_prime_scans=PASS\n"
                  << "local_interval_count=" << local.size() << '\n'
                  << "intervening_pair6_count=0\n"
                  << "predecessor_D_upper_strict_negative=PASS\n"
                  << "candidate_D_lower_strict_positive=PASS\n"
                  << "arb_precision_bits=" << discrepancies[0].precision << '\n'
                  << "arb_mpfr_overlap=PASS\n"
                  << "historical_inputs_read=false\n"
                  << "e5_performed=false\n"
                  << "unresolved_count=0\n"
                  << "OUTPUTS=PASS\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "E4_STATUS=BLOCKED " << error.what() << '\n';
        return 1;
    }
}
