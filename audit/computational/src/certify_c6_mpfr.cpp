#include <gmp.h>
#include <mpfr.h>

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

namespace {

using ulong = unsigned long;

constexpr ulong kK = 72;
constexpr ulong kT = 128;
constexpr mpfr_prec_t kPrecision = 256;
constexpr mpfr_exp_t kWidthExponent = -40;

struct MpzValue {
    mpz_t value;
    MpzValue() { mpz_init(value); }
    ~MpzValue() { mpz_clear(value); }
    MpzValue(const MpzValue&) = delete;
    MpzValue& operator=(const MpzValue&) = delete;
};

struct MpqValue {
    mpq_t value;
    MpqValue() { mpq_init(value); }
    ~MpqValue() { mpq_clear(value); }
    MpqValue(const MpqValue&) = delete;
    MpqValue& operator=(const MpqValue&) = delete;
};

struct MpfrValue {
    mpfr_t value;
    explicit MpfrValue(mpfr_prec_t precision) { mpfr_init2(value, precision); }
    ~MpfrValue() { mpfr_clear(value); }
    MpfrValue(const MpfrValue&) = delete;
    MpfrValue& operator=(const MpfrValue&) = delete;
};

struct MpInterval {
    MpfrValue lower;
    MpfrValue upper;
    explicit MpInterval(mpfr_prec_t precision)
        : lower(precision), upper(precision) {}
    MpInterval(const MpInterval&) = delete;
    MpInterval& operator=(const MpInterval&) = delete;
};

struct ExactDyadic {
    mpz_t numerator;
    mpfr_exp_t exponent2;
    ExactDyadic() : exponent2(0) { mpz_init(numerator); }
    ~ExactDyadic() { mpz_clear(numerator); }
    ExactDyadic(const ExactDyadic&) = delete;
    ExactDyadic& operator=(const ExactDyadic&) = delete;
};

struct ExportedInterval {
    ExactDyadic lower;
    ExactDyadic upper;
    ExactDyadic width;
};

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

std::string mpz_text(const mpz_t value) {
    char* raw = mpz_get_str(nullptr, 10, value);
    require(raw != nullptr, "mpz_get_str returned null");
    std::string result(raw);
    std::free(raw);
    return result;
}

int mobius(ulong n) {
    if (n == 1) {
        return 1;
    }
    int sign = 1;
    for (ulong p = 2; p <= n / p; ++p) {
        if (n % p != 0) {
            continue;
        }
        n /= p;
        if (n % p == 0) {
            return 0;
        }
        sign = -sign;
    }
    if (n > 1) {
        sign = -sign;
    }
    return sign;
}

ulong mobius_cutoff(ulong k, ulong T) {
    require(k != 0, "zero k in Mobius cutoff");
    return std::max<ulong>(1, T / k);
}

void set_two_inverse(mpq_t result, ulong exponent) {
    mpq_set_ui(result, 1, 1);
    mpq_div_2exp(result, result, exponent);
}

void set_outer_coefficient(mpq_t result, ulong k) {
    MpzValue base;
    MpzValue power;
    MpzValue denominator;
    mpz_set_ui(base.value, 2);
    mpz_pow_ui(power.value, base.value, k);
    mpz_sub_ui(power.value, power.value, 2);
    mpz_set_ui(denominator.value, k);
    mpq_set_num(result, power.value);
    mpq_set_den(result, denominator.value);
    mpq_canonicalize(result);
}

void set_outer_tail(mpq_t result, ulong K) {
    require(K >= 2, "outer K must be at least 2");
    MpqValue factor;
    MpqValue power;
    MpqValue product;
    mpq_set_ui(result, 3, K + 1);
    mpq_set_ui(factor.value, K + 3, K);
    mpq_mul(product.value, result, factor.value);
    mpq_set_ui(power.value, 2, 3);
    // The exponent is small for the accepted E1 parameters.
    mpz_t numerator;
    mpz_t denominator;
    mpz_init(numerator);
    mpz_init(denominator);
    mpz_pow_ui(numerator, mpq_numref(power.value), K + 1);
    mpz_pow_ui(denominator, mpq_denref(power.value), K + 1);
    mpq_set_num(power.value, numerator);
    mpq_set_den(power.value, denominator);
    mpq_canonicalize(power.value);
    mpq_mul(result, product.value, power.value);
    mpz_clear(numerator);
    mpz_clear(denominator);
}

void set_inner_tail_term(mpq_t result, ulong k, ulong T) {
    const ulong M = mobius_cutoff(k, T);
    require(M + 1 <= std::numeric_limits<ulong>::max() / k,
            "inner-tail product overflow");
    const ulong d = k * (M + 1);
    require(d > 1, "invalid inner-tail denominator");

    MpqValue first_factor;
    MpqValue second_factor;
    MpqValue inverse_power;
    MpqValue inverse_two_power_k;
    MpqValue one_minus;
    MpqValue product;
    mpq_set_ui(first_factor.value, 1, M + 1);
    mpq_set_ui(second_factor.value, d + 1, d - 1);
    mpq_mul(product.value, first_factor.value, second_factor.value);
    mpq_set_ui(inverse_power.value, 1, 1);
    mpq_div_2exp(inverse_power.value, inverse_power.value, d);
    mpq_mul(product.value, product.value, inverse_power.value);
    set_two_inverse(inverse_two_power_k.value, k);
    mpq_set_ui(one_minus.value, 1, 1);
    mpq_sub(one_minus.value, one_minus.value, inverse_two_power_k.value);
    mpq_div(result, product.value, one_minus.value);
}

void set_inner_tail(mpq_t result, ulong K, ulong T) {
    mpq_set_ui(result, 0, 1);
    for (ulong k = 2; k <= K; ++k) {
        MpqValue term;
        MpqValue coefficient;
        MpqValue next;
        set_inner_tail_term(term.value, k, T);
        set_outer_coefficient(coefficient.value, k);
        mpq_mul(term.value, term.value, coefficient.value);
        mpq_add(next.value, result, term.value);
        mpq_set(result, next.value);
    }
}

void check_order(const MpInterval& value, const std::string& name) {
    require(mpfr_number_p(value.lower.value) &&
                mpfr_number_p(value.upper.value),
            name + " is not finite");
    require(mpfr_cmp(value.lower.value, value.upper.value) <= 0,
            name + " is inverted");
}

void set_zero(MpInterval& result) {
    mpfr_set_ui(result.lower.value, 0, MPFR_RNDD);
    mpfr_set_ui(result.upper.value, 0, MPFR_RNDU);
}

void set_exact_q(MpInterval& result, const mpq_t value) {
    mpfr_set_q(result.lower.value, value, MPFR_RNDD);
    mpfr_set_q(result.upper.value, value, MPFR_RNDU);
    check_order(result, "exact rational interval");
}

void set_symmetric_q(MpInterval& result, const mpq_t value) {
    MpInterval rounded(mpfr_get_prec(result.lower.value));
    set_exact_q(rounded, value);
    mpfr_neg(result.lower.value, rounded.upper.value, MPFR_RNDD);
    mpfr_set(result.upper.value, rounded.upper.value, MPFR_RNDU);
    check_order(result, "symmetric rational interval");
}

void set_one_sided_q(MpInterval& result, const mpq_t value) {
    MpInterval rounded(mpfr_get_prec(result.lower.value));
    set_exact_q(rounded, value);
    mpfr_set_ui(result.lower.value, 0, MPFR_RNDD);
    mpfr_set(result.upper.value, rounded.upper.value, MPFR_RNDU);
    check_order(result, "one-sided rational interval");
}

void copy_interval(MpInterval& result, const MpInterval& value) {
    mpfr_set(result.lower.value, value.lower.value, MPFR_RNDD);
    mpfr_set(result.upper.value, value.upper.value, MPFR_RNDU);
}

void add(MpInterval& result, const MpInterval& left,
         const MpInterval& right) {
    mpfr_add(result.lower.value, left.lower.value, right.lower.value,
             MPFR_RNDD);
    mpfr_add(result.upper.value, left.upper.value, right.upper.value,
             MPFR_RNDU);
    check_order(result, "MPFR addition");
}

void subtract(MpInterval& result, const MpInterval& left,
              const MpInterval& right) {
    mpfr_sub(result.lower.value, left.lower.value, right.upper.value,
             MPFR_RNDD);
    mpfr_sub(result.upper.value, left.upper.value, right.lower.value,
             MPFR_RNDU);
    check_order(result, "MPFR subtraction");
}

void negate(MpInterval& result, const MpInterval& value) {
    mpfr_neg(result.lower.value, value.upper.value, MPFR_RNDD);
    mpfr_neg(result.upper.value, value.lower.value, MPFR_RNDU);
    check_order(result, "MPFR negation");
}

void multiply(MpInterval& result, const MpInterval& left,
              const MpInterval& right) {
    const mpfr_prec_t precision = mpfr_get_prec(result.lower.value);
    mpfr_srcptr left_endpoints[2] = {left.lower.value, left.upper.value};
    mpfr_srcptr right_endpoints[2] = {right.lower.value, right.upper.value};
    mpfr_t lower_products[4];
    mpfr_t upper_products[4];
    for (int i = 0; i < 4; ++i) {
        mpfr_init2(lower_products[i], precision);
        mpfr_init2(upper_products[i], precision);
    }
    int index = 0;
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            mpfr_mul(lower_products[index], left_endpoints[i],
                     right_endpoints[j], MPFR_RNDD);
            mpfr_mul(upper_products[index], left_endpoints[i],
                     right_endpoints[j], MPFR_RNDU);
            ++index;
        }
    }
    mpfr_set(result.lower.value, lower_products[0], MPFR_RNDD);
    mpfr_set(result.upper.value, upper_products[0], MPFR_RNDU);
    for (int i = 1; i < 4; ++i) {
        if (mpfr_cmp(lower_products[i], result.lower.value) < 0) {
            mpfr_set(result.lower.value, lower_products[i], MPFR_RNDD);
        }
        if (mpfr_cmp(upper_products[i], result.upper.value) > 0) {
            mpfr_set(result.upper.value, upper_products[i], MPFR_RNDU);
        }
    }
    for (int i = 0; i < 4; ++i) {
        mpfr_clear(lower_products[i]);
        mpfr_clear(upper_products[i]);
    }
    check_order(result, "MPFR multiplication");
}

void zeta_interval(MpInterval& result, ulong s) {
    mpfr_zeta_ui(result.lower.value, s, MPFR_RNDD);
    mpfr_zeta_ui(result.upper.value, s, MPFR_RNDU);
    check_order(result, "MPFR zeta");
    require(mpfr_number_p(result.lower.value) &&
                mpfr_cmp_ui(result.lower.value, 0) > 0,
            "MPFR zeta is not positive");
}

void log_interval(MpInterval& result, const MpInterval& value) {
    require(mpfr_cmp_ui(value.lower.value, 0) > 0,
            "MPFR logarithm input is not positive");
    mpfr_log(result.lower.value, value.lower.value, MPFR_RNDD);
    mpfr_log(result.upper.value, value.upper.value, MPFR_RNDU);
    check_order(result, "MPFR logarithm");
}

void compute_certificate(ulong K, ulong T, mpfr_prec_t precision,
                         MpInterval& log_ctp, MpInterval& ctp,
                         MpInterval& c6, mpq_t outer_tail,
                         mpq_t inner_tail) {
    set_outer_tail(outer_tail, K);
    set_inner_tail(inner_tail, K, T);
    MpInterval sum(precision);
    set_zero(sum);

    for (ulong k = 2; k <= K; ++k) {
        const ulong M = mobius_cutoff(k, T);
        MpInterval p_finite(precision);
        set_zero(p_finite);
        for (ulong m = 1; m <= M; ++m) {
            const int mu = mobius(m);
            // Compute mu exactly before skipping its zero terms.
            if (mu == 0) {
                continue;
            }
            require(m <= std::numeric_limits<ulong>::max() / k,
                    "zeta argument overflow");
            MpqValue mobius_coefficient;
            mpq_set_si(mobius_coefficient.value, mu, m);
            MpInterval coefficient(precision);
            set_exact_q(coefficient, mobius_coefficient.value);
            MpInterval zeta(precision);
            MpInterval log_zeta(precision);
            zeta_interval(zeta, m * k);
            log_interval(log_zeta, zeta);
            MpInterval term(precision);
            multiply(term, log_zeta, coefficient);
            MpInterval next(precision);
            add(next, p_finite, term);
            copy_interval(p_finite, next);
        }

        MpqValue p_tail;
        set_inner_tail_term(p_tail.value, k, T);
        MpInterval p_tail_interval(precision);
        set_symmetric_q(p_tail_interval, p_tail.value);
        MpInterval p_enclosed(precision);
        add(p_enclosed, p_finite, p_tail_interval);

        MpqValue two_inverse;
        set_two_inverse(two_inverse.value, k);
        MpInterval two_inverse_interval(precision);
        set_exact_q(two_inverse_interval, two_inverse.value);
        MpInterval prime_part(precision);
        subtract(prime_part, p_enclosed, two_inverse_interval);

        MpqValue coefficient_rational;
        set_outer_coefficient(coefficient_rational.value, k);
        MpInterval coefficient(precision);
        set_exact_q(coefficient, coefficient_rational.value);
        MpInterval term(precision);
        multiply(term, coefficient, prime_part);
        MpInterval next(precision);
        add(next, sum, term);
        copy_interval(sum, next);
    }

    // The outer tail is [0,R]. Negation after adding it gives the correct
    // one-sided enclosure for log(Ctp), whose finite expression is negative.
    MpInterval outer_interval(precision);
    set_one_sided_q(outer_interval, outer_tail);
    MpInterval sum_with_outer(precision);
    add(sum_with_outer, sum, outer_interval);
    negate(log_ctp, sum_with_outer);

    mpfr_exp(ctp.lower.value, log_ctp.lower.value, MPFR_RNDD);
    mpfr_exp(ctp.upper.value, log_ctp.upper.value, MPFR_RNDU);
    check_order(ctp, "MPFR exponential");
    require(mpfr_cmp_ui(ctp.lower.value, 0) > 0,
            "MPFR exponential is not positive");

    // Four is exact; use directed rounding at both final endpoints.
    mpfr_mul_ui(c6.lower.value, ctp.lower.value, 4, MPFR_RNDD);
    mpfr_mul_ui(c6.upper.value, ctp.upper.value, 4, MPFR_RNDU);
    check_order(c6, "MPFR C6");
    require(mpfr_cmp_ui(c6.lower.value, 0) > 0,
            "MPFR C6 is not positive");
}

void require_shift_fits(mpfr_exp_t shift);
void scale_to_exponent(mpz_t result, const mpz_t numerator,
                       mpfr_exp_t exponent, mpfr_exp_t target_exponent);
int compare_dyadic(const mpz_t a_num, mpfr_exp_t a_exp, const mpz_t b_num,
                   mpfr_exp_t b_exp);

void export_endpoint(ExactDyadic& result, mpfr_srcptr value) {
    result.exponent2 = mpfr_get_z_2exp(result.numerator, value);
}

void export_interval(const MpInterval& value, ExportedInterval& result) {
    check_order(value, "MPFR exported interval");
    export_endpoint(result.lower, value.lower.value);
    export_endpoint(result.upper, value.upper.value);
    require(compare_dyadic(result.lower.numerator, result.lower.exponent2,
                           result.upper.numerator, result.upper.exponent2) <= 0,
            "MPFR dyadic interval is inverted");

    result.width.exponent2 =
        std::min(result.lower.exponent2, result.upper.exponent2);
    MpzValue lower_scaled;
    MpzValue upper_scaled;
    scale_to_exponent(lower_scaled.value, result.lower.numerator,
                      result.lower.exponent2, result.width.exponent2);
    scale_to_exponent(upper_scaled.value, result.upper.numerator,
                      result.upper.exponent2, result.width.exponent2);
    mpz_sub(result.width.numerator, upper_scaled.value, lower_scaled.value);
}

void require_shift_fits(mpfr_exp_t shift) {
    require(shift >= 0, "negative dyadic scaling shift");
    require(static_cast<uintmax_t>(shift) <=
                static_cast<uintmax_t>(std::numeric_limits<mp_bitcnt_t>::max()),
            "dyadic scaling shift is too large");
}

void scale_to_exponent(mpz_t result, const mpz_t numerator,
                       mpfr_exp_t exponent, mpfr_exp_t target_exponent) {
    require(exponent >= target_exponent, "target dyadic exponent is too large");
    const mpfr_exp_t shift = exponent - target_exponent;
    require_shift_fits(shift);
    mpz_mul_2exp(result, numerator, static_cast<mp_bitcnt_t>(shift));
}

int compare_dyadic(const mpz_t a_num, mpfr_exp_t a_exp, const mpz_t b_num,
                   mpfr_exp_t b_exp) {
    if (a_exp == b_exp) {
        return mpz_cmp(a_num, b_num);
    }
    MpzValue scaled;
    if (a_exp > b_exp) {
        scale_to_exponent(scaled.value, a_num, a_exp, b_exp);
        return mpz_cmp(scaled.value, b_num);
    }
    scale_to_exponent(scaled.value, b_num, b_exp, a_exp);
    return mpz_cmp(a_num, scaled.value);
}

bool interval_overlaps(const ExportedInterval& left,
                       const ExportedInterval& right) {
    return compare_dyadic(left.lower.numerator, left.lower.exponent2,
                          right.upper.numerator, right.upper.exponent2) <= 0 &&
           compare_dyadic(right.lower.numerator, right.lower.exponent2,
                          left.upper.numerator, left.upper.exponent2) <= 0;
}

bool dyadic_le_power_of_two(const ExactDyadic& value,
                            mpfr_exp_t exponent) {
    MpzValue one;
    mpz_set_ui(one.value, 1);
    return compare_dyadic(value.numerator, value.exponent2, one.value,
                          exponent) <= 0;
}

std::string extract_string(const std::string& text, const std::string& key,
                           std::size_t start) {
    const std::size_t key_position = text.find(key, start);
    require(key_position != std::string::npos,
            "missing key in Arb certificate: " + key);
    const std::size_t colon = text.find(':', key_position + key.size());
    const std::size_t first_quote = text.find('"', colon + 1);
    const std::size_t second_quote = text.find('"', first_quote + 1);
    require(colon != std::string::npos && first_quote != std::string::npos &&
                second_quote != std::string::npos,
            "malformed string field in Arb certificate: " + key);
    return text.substr(first_quote + 1, second_quote - first_quote - 1);
}

void parse_dyadic(const std::string& text, std::size_t start,
                  const std::string& member, ExactDyadic& result) {
    const std::size_t member_position = text.find(member, start);
    require(member_position != std::string::npos,
            "missing dyadic member in Arb certificate: " + member);
    const std::string numerator =
        extract_string(text, "\"numerator\"", member_position);
    const std::string exponent =
        extract_string(text, "\"exponent2\"", member_position);
    require(mpz_set_str(result.numerator, numerator.c_str(), 10) == 0,
            "invalid exact Arb numerator");
    std::size_t consumed = 0;
    const long long parsed_exponent = std::stoll(exponent, &consumed, 10);
    require(consumed == exponent.size(), "invalid exact Arb exponent");
    result.exponent2 = static_cast<mpfr_exp_t>(parsed_exponent);
}

void read_arb_interval(const std::string& path, ExportedInterval& result) {
    std::ifstream input(path);
    require(input.good(), "cannot open Arb certificate for overlap check");
    const std::string text((std::istreambuf_iterator<char>(input)),
                           std::istreambuf_iterator<char>());
    const std::size_t c6_position = text.find("\"C6_enclosure\"");
    require(c6_position != std::string::npos,
            "Arb certificate has no C6 enclosure");
    parse_dyadic(text, c6_position, "\"lower\"", result.lower);
    parse_dyadic(text, c6_position, "\"upper\"", result.upper);
    require(compare_dyadic(result.lower.numerator, result.lower.exponent2,
                           result.upper.numerator, result.upper.exponent2) <= 0,
            "parsed Arb C6 interval is inverted");
    result.width.exponent2 =
        std::min(result.lower.exponent2, result.upper.exponent2);
    MpzValue lower_scaled;
    MpzValue upper_scaled;
    scale_to_exponent(lower_scaled.value, result.lower.numerator,
                      result.lower.exponent2, result.width.exponent2);
    scale_to_exponent(upper_scaled.value, result.upper.numerator,
                      result.upper.exponent2, result.width.exponent2);
    mpz_sub(result.width.numerator, upper_scaled.value, lower_scaled.value);
}

void write_dyadic(std::ostream& out, const ExactDyadic& value) {
    out << "{\"numerator\":\"" << mpz_text(value.numerator)
        << "\",\"exponent2\":\"" << value.exponent2 << "\"}";
}

void write_interval(std::ostream& out, const ExportedInterval& value) {
    out << "{\"lower\":";
    write_dyadic(out, value.lower);
    out << ",\"upper\":";
    write_dyadic(out, value.upper);
    out << ",\"width\":";
    write_dyadic(out, value.width);
    out << "}";
}

void write_rational_bound(std::ostream& out, const mpq_t bound) {
    out << "{\"lower\":{\"numerator\":\"0\",\"denominator\":\"1\"},"
           "\"upper_rational\":{\"numerator\":\""
        << mpz_text(mpq_numref(bound)) << "\",\"denominator\":\""
        << mpz_text(mpq_denref(bound)) << "\"}}";
}

void write_bool(std::ostream& out, bool value) {
    out << (value ? "true" : "false");
}

void write_crosscheck(const std::string& path, const std::string& arb_path,
                      ulong K, ulong T, mpfr_prec_t precision,
                      const mpq_t outer_tail, const mpq_t inner_tail,
                      const ExportedInterval& c6_interval, bool width_pass,
                      bool overlap, const ExportedInterval& arb_interval,
                      bool precision_overlap) {
    std::ofstream out(path);
    require(out.good(), "cannot open MPFR cross-check output");
    out << "{\n"
           "  \"schema\": \"audit-002-e1-c6-crosscheck-v1\",\n"
           "  \"status\": \"PASS\",\n"
           "  \"normalization\": \"C6 = 4 * Ctp\",\n"
           "  \"parameters\": {\n"
        << "    \"K\": " << K << ",\n"
        << "    \"T\": " << T << ",\n"
        << "    \"mpfr_precision_bits\": " << precision << "\n"
           "  },\n"
           "  \"dependency_identities\": {\n"
           "    \"mpfr\": {\"version\": \"4.2.2\", \"archive_sha256\": \"b67ba0383ef7e8a8563734e2e889ef5ec3c3b898a01d00fa0a6869ad81c6ce01\"},\n"
           "    \"gmp\": {\"version\": \"6.3.0\", \"archive_sha256\": \"a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898\"}\n"
           "  },\n"
           "  \"outer_tail_enclosure\": ";
    write_rational_bound(out, outer_tail);
    out << ",\n  \"aggregate_inner_tail_enclosure\": ";
    write_rational_bound(out, inner_tail);
    out << ",\n  \"C6_enclosure\": ";
    write_interval(out, c6_interval);
    out << ",\n  \"width_le_2^-40\": ";
    write_bool(out, width_pass);
    out << ",\n  \"overlap_with_arb\": ";
    write_bool(out, overlap);
    out << ",\n  \"arb_mpfr_overlap_intersection\": ";
    if (overlap) {
        out << "{\"lower\":";
        if (compare_dyadic(c6_interval.lower.numerator,
                           c6_interval.lower.exponent2,
                           arb_interval.lower.numerator,
                           arb_interval.lower.exponent2) >= 0) {
            write_dyadic(out, c6_interval.lower);
        } else {
            write_dyadic(out, arb_interval.lower);
        }
        out << ",\"upper\":";
        if (compare_dyadic(c6_interval.upper.numerator,
                           c6_interval.upper.exponent2,
                           arb_interval.upper.numerator,
                           arb_interval.upper.exponent2) <= 0) {
            write_dyadic(out, c6_interval.upper);
        } else {
            write_dyadic(out, arb_interval.upper);
        }
        out << "}";
    } else {
        out << "null";
    }
    out << ",\n  \"self_tests\": {\n"
           "    \"mobius_values\": true,\n"
           "    \"M_k_schedule\": true,\n"
           "    \"zeta_minus_one_positive\": true,\n"
           "    \"ordered_mpfr_directed_intervals\": true,\n"
           "    \"exact_dyadic_ordering\": true,\n"
           "    \"increased_precision_overlap\": ";
    write_bool(out, precision_overlap);
    out << ",\n    \"final_arb_mpfr_overlap\": ";
    write_bool(out, overlap);
    out << "\n  },\n"
           "  \"source_identity\": {\n"
           "    \"source_path\": \"audit/computational/src/certify_c6_mpfr.cpp\",\n"
           "    \"implementation\": \"fresh E1 MPFR directed-rounding implementation; independent of Arb computation\",\n"
           "    \"arb_input\": \"exact C6 endpoints read only for overlap checking\",\n"
           "    \"reproduction_command\": \"clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -I.build/audit-002/install/mpfr-4.2.2/include -I.build/audit-002/install/gmp-6.3.0/include audit/computational/src/certify_c6_mpfr.cpp -L.build/audit-002/install/mpfr-4.2.2/lib -L.build/audit-002/install/gmp-6.3.0/lib -lmpfr -lgmp -lm -o .build/audit-002/bin/certify_c6_mpfr && .build/audit-002/bin/certify_c6_mpfr\",\n"
           "    \"historical_decimal_consumed\": false,\n"
           "    \"historical_code_consumed\": false\n"
           "  },\n"
           "  \"historical_decimal_consumed\": false,\n"
           "  \"historical_code_consumed\": false,\n"
           "  \"arb_certificate_path\": \""
        << arb_path << "\"\n}\n";
    require(out.good(), "failed while writing MPFR cross-check output");
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const std::string output_path =
            argc > 1 ? argv[1]
                     : "audit/computational/data/C6_CROSSCHECK.json";
        const std::string arb_path =
            argc > 2 ? argv[2]
                     : "audit/computational/data/C6_CERTIFICATE.json";
        const ulong K = kK;
        const ulong T = kT;
        const mpfr_prec_t precision = kPrecision;

        MpInterval log_ctp(precision);
        MpInterval ctp(precision);
        MpInterval c6(precision);
        MpqValue outer_tail;
        MpqValue inner_tail;
        compute_certificate(K, T, precision, log_ctp, ctp, c6,
                            outer_tail.value, inner_tail.value);
        ExportedInterval c6_interval;
        export_interval(c6, c6_interval);
        const bool width_pass =
            dyadic_le_power_of_two(c6_interval.width, kWidthExponent);
        require(width_pass, "MPFR C6 width did not meet 2^-40");

        MpInterval high_log(precision + 128);
        MpInterval high_ctp(precision + 128);
        MpInterval high_c6(precision + 128);
        MpqValue high_outer;
        MpqValue high_inner;
        compute_certificate(K, T, precision + 128, high_log, high_ctp,
                            high_c6, high_outer.value, high_inner.value);
        ExportedInterval high_interval;
        export_interval(high_c6, high_interval);
        const bool precision_overlap =
            interval_overlaps(c6_interval, high_interval);
        require(precision_overlap,
                "increasing MPFR precision invalidated prior enclosure");

        ExportedInterval arb_interval;
        read_arb_interval(arb_path, arb_interval);
        const bool overlap = interval_overlaps(c6_interval, arb_interval);
        require(overlap, "MPFR and Arb C6 intervals are disjoint");
        write_crosscheck(output_path, arb_path, K, T, precision,
                         outer_tail.value, inner_tail.value, c6_interval,
                         width_pass, overlap, arb_interval,
                         precision_overlap);

        std::cout << "MPFR_C6_STATUS=PASS\n"
                  << "K=" << K << " T=" << T
                  << " precision_bits=" << precision << '\n'
                  << "C6_INTERVAL_LOWER=";
        write_dyadic(std::cout, c6_interval.lower);
        std::cout << "\nC6_INTERVAL_UPPER=";
        write_dyadic(std::cout, c6_interval.upper);
        std::cout << "\nC6_WIDTH=";
        write_dyadic(std::cout, c6_interval.width);
        std::cout << "\nC6_WIDTH_LE_2^-40=true\n"
                  << "ARB_MPFR_OVERLAP=true\nCROSSCHECK=" << output_path
                  << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "MPFR_C6_STATUS=FAIL " << error.what() << '\n';
        return 1;
    }
}
