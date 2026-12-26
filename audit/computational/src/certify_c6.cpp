#include <flint/arb.h>
#include <flint/arf.h>
#include <flint/flint.h>
#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using ulong = ::ulong;

constexpr ulong kInitialK = 72;
constexpr ulong kInitialT = 128;
constexpr slong kInitialPrecision = 256;
constexpr slong kWidthExponent = -40;

struct FmpzValue {
    fmpz_t value;
    FmpzValue() { fmpz_init(value); }
    ~FmpzValue() { fmpz_clear(value); }
    FmpzValue(const FmpzValue&) = delete;
    FmpzValue& operator=(const FmpzValue&) = delete;
};

struct FmpqValue {
    fmpq_t value;
    FmpqValue() { fmpq_init(value); }
    ~FmpqValue() { fmpq_clear(value); }
    FmpqValue(const FmpqValue&) = delete;
    FmpqValue& operator=(const FmpqValue&) = delete;
};

struct ArfValue {
    arf_t value;
    ArfValue() { arf_init(value); }
    ~ArfValue() { arf_clear(value); }
    ArfValue(const ArfValue&) = delete;
    ArfValue& operator=(const ArfValue&) = delete;
};

struct ArbValue {
    arb_t value;
    ArbValue() { arb_init(value); }
    ~ArbValue() { arb_clear(value); }
    ArbValue(const ArbValue&) = delete;
    ArbValue& operator=(const ArbValue&) = delete;
};

struct ExactDyadic {
    fmpz_t numerator;
    fmpz_t exponent2;
    ExactDyadic() {
        fmpz_init(numerator);
        fmpz_init(exponent2);
    }
    ~ExactDyadic() {
        fmpz_clear(numerator);
        fmpz_clear(exponent2);
    }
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

std::string fmpz_text(const fmpz_t value) {
    char* raw = fmpz_get_str(nullptr, 10, value);
    require(raw != nullptr, "fmpz_get_str returned null");
    std::string result(raw);
    flint_free(raw);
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
    const ulong quotient = T / k;
    return std::max<ulong>(1, quotient);
}

void set_two_inverse(fmpq_t result, ulong exponent) {
    fmpq_one(result);
    fmpq_div_2exp(result, result, exponent);
}

void set_outer_coefficient(fmpq_t result, ulong k) {
    FmpzValue base;
    FmpzValue power;
    FmpzValue denominator;
    fmpz_set_ui(base.value, 2);
    fmpz_pow_ui(power.value, base.value, k);
    fmpz_sub_ui(power.value, power.value, 2);
    fmpz_set_ui(denominator.value, k);
    fmpq_set_fmpz_frac(result, power.value, denominator.value);
}

void set_outer_tail(fmpq_t result, ulong K) {
    require(K >= 2, "outer K must be at least 2");
    FmpqValue factor;
    FmpqValue power;
    FmpqValue product;
    fmpq_set_ui(result, 3, K + 1);
    fmpq_set_ui(factor.value, K + 3, K);
    fmpq_mul(product.value, result, factor.value);
    fmpq_set_ui(power.value, 2, 3);
    require(K + 1 <= static_cast<ulong>(std::numeric_limits<slong>::max()),
            "outer K exceeds fmpq exponent range");
    fmpq_pow_si(power.value, power.value, static_cast<slong>(K + 1));
    fmpq_mul(result, product.value, power.value);
}

void set_inner_tail_term(fmpq_t result, ulong k, ulong T) {
    const ulong M = mobius_cutoff(k, T);
    const ulong d = k * (M + 1);
    require(d > 1, "invalid inner-tail denominator");

    FmpqValue first_factor;
    FmpqValue second_factor;
    FmpqValue inverse_power;
    FmpqValue inverse_two_power_k;
    FmpqValue one_minus;
    FmpqValue product;

    fmpq_set_ui(first_factor.value, 1, M + 1);
    // 1 + 2/(k(M+1)-1) = (d+1)/(d-1).
    fmpq_set_ui(second_factor.value, d + 1, d - 1);
    fmpq_mul(product.value, first_factor.value, second_factor.value);

    fmpq_one(inverse_power.value);
    fmpq_div_2exp(inverse_power.value, inverse_power.value, d);
    fmpq_mul(product.value, product.value, inverse_power.value);

    set_two_inverse(inverse_two_power_k.value, k);
    fmpq_one(one_minus.value);
    fmpq_sub(one_minus.value, one_minus.value, inverse_two_power_k.value);
    fmpq_div(result, product.value, one_minus.value);
}

void set_inner_tail(fmpq_t result, ulong K, ulong T) {
    fmpq_zero(result);
    for (ulong k = 2; k <= K; ++k) {
        FmpqValue term;
        FmpqValue coefficient;
        set_inner_tail_term(term.value, k, T);
        set_outer_coefficient(coefficient.value, k);
        fmpq_mul(term.value, term.value, coefficient.value);
        FmpqValue next;
        fmpq_add(next.value, result, term.value);
        fmpq_set(result, next.value);
    }
}

void export_interval(const arb_t value, ExportedInterval& result) {
    require(arb_is_finite(value), "Arb value is not finite");
    arb_get_interval_fmpz_2exp(result.lower.numerator,
                               result.upper.numerator,
                               result.lower.exponent2, value);
    fmpz_set(result.upper.exponent2, result.lower.exponent2);
    require(fmpz_cmp(result.lower.numerator, result.upper.numerator) <= 0,
            "Arb exported interval is inverted");
    fmpz_sub(result.width.numerator, result.upper.numerator,
             result.lower.numerator);
    fmpz_set(result.width.exponent2, result.lower.exponent2);
}

int compare_dyadic(const fmpz_t a_num, const fmpz_t a_exp,
                   const fmpz_t b_num, const fmpz_t b_exp) {
    require(fmpz_fits_si(a_exp) && fmpz_fits_si(b_exp),
            "dyadic exponent exceeds signed machine range");
    const slong a_exponent = fmpz_get_si(a_exp);
    const slong b_exponent = fmpz_get_si(b_exp);
    if (a_exponent == b_exponent) {
        return fmpz_cmp(a_num, b_num);
    }
    FmpzValue scaled;
    if (a_exponent > b_exponent) {
        const slong shift = a_exponent - b_exponent;
        fmpz_mul_2exp(scaled.value, a_num, static_cast<ulong>(shift));
        return fmpz_cmp(scaled.value, b_num);
    }
    const slong shift = b_exponent - a_exponent;
    fmpz_mul_2exp(scaled.value, b_num, static_cast<ulong>(shift));
    return fmpz_cmp(a_num, scaled.value);
}

bool interval_overlaps(const ExportedInterval& a,
                       const ExportedInterval& b) {
    return compare_dyadic(a.lower.numerator, a.lower.exponent2,
                          b.upper.numerator, b.upper.exponent2) <= 0 &&
           compare_dyadic(b.lower.numerator, b.lower.exponent2,
                          a.upper.numerator, a.upper.exponent2) <= 0;
}

bool dyadic_le_power_of_two(const ExactDyadic& value, slong exponent) {
    FmpzValue target_num;
    FmpzValue target_exp;
    fmpz_one(target_num.value);
    fmpz_set_si(target_exp.value, exponent);
    return compare_dyadic(value.numerator, value.exponent2,
                          target_num.value, target_exp.value) <= 0;
}

void make_tail_interval(arb_t result, const fmpq_t bound, slong precision,
                        bool one_sided) {
    require(fmpq_sgn(bound) >= 0, "tail bound is negative");
    ArbValue rounded_bound;
    arb_set_fmpq(rounded_bound.value, bound, precision);
    ExportedInterval exported;
    export_interval(rounded_bound.value, exported);

    ArfValue lower;
    ArfValue upper;
    arf_set_fmpz_2exp(upper.value, exported.upper.numerator,
                      exported.upper.exponent2);
    if (one_sided) {
        arf_zero(lower.value);
    } else {
        arf_neg(lower.value, upper.value);
    }
    arb_set_interval_arf(result, lower.value, upper.value, precision);
}

void compute_certificate(ulong K, ulong T, slong precision, arb_t log_ctp,
                         arb_t ctp, arb_t c6, fmpq_t outer_tail,
                         fmpq_t inner_tail) {
    require(K >= 2, "K must be at least 2");
    require(T >= 1, "T must be positive");
    set_outer_tail(outer_tail, K);
    set_inner_tail(inner_tail, K, T);

    ArbValue sum;
    arb_zero(sum.value);
    for (ulong k = 2; k <= K; ++k) {
        const ulong M = mobius_cutoff(k, T);
        ArbValue p_finite;
        arb_zero(p_finite.value);
        for (ulong m = 1; m <= M; ++m) {
            const int mu = mobius(m);
            // The exact Mobius value is computed before zero terms are skipped.
            if (mu == 0) {
                continue;
            }
            require(m <= std::numeric_limits<ulong>::max() / k,
                    "zeta argument overflow");
            FmpqValue mobius_coefficient;
            fmpq_set_si(mobius_coefficient.value, mu, m);
            ArbValue coefficient;
            arb_set_fmpq(coefficient.value, mobius_coefficient.value,
                         precision);

            ArbValue zeta;
            ArbValue log_zeta;
            arb_zeta_ui(zeta.value, m * k, precision);
            require(arb_is_finite(zeta.value) && arb_is_positive(zeta.value),
                    "Arb zeta result is not finite and positive");
            arb_log(log_zeta.value, zeta.value, precision);

            ArbValue term;
            arb_mul(term.value, log_zeta.value, coefficient.value, precision);
            arb_add(p_finite.value, p_finite.value, term.value, precision);
        }

        FmpqValue p_tail;
        set_inner_tail_term(p_tail.value, k, T);
        ArbValue p_tail_interval;
        make_tail_interval(p_tail_interval.value, p_tail.value, precision,
                           false);
        ArbValue p_enclosed;
        arb_add(p_enclosed.value, p_finite.value, p_tail_interval.value,
                precision);

        FmpqValue two_inverse;
        set_two_inverse(two_inverse.value, k);
        ArbValue two_inverse_arb;
        arb_set_fmpq(two_inverse_arb.value, two_inverse.value, precision);
        ArbValue prime_part;
        arb_sub(prime_part.value, p_enclosed.value, two_inverse_arb.value,
                precision);

        FmpqValue coefficient_rational;
        set_outer_coefficient(coefficient_rational.value, k);
        ArbValue coefficient;
        arb_set_fmpq(coefficient.value, coefficient_rational.value, precision);
        ArbValue term;
        arb_mul(term.value, coefficient.value, prime_part.value, precision);
        arb_add(sum.value, sum.value, term.value, precision);
    }

    // The missing outer terms are nonnegative before the outer minus sign.
    // Add [0, R_outer] first, then negate: [-S_upper-R, -S_lower].
    ArbValue outer_interval;
    make_tail_interval(outer_interval.value, outer_tail, precision, true);
    ArbValue sum_with_outer_tail;
    arb_add(sum_with_outer_tail.value, sum.value, outer_interval.value,
            precision);
    arb_neg(log_ctp, sum_with_outer_tail.value);
    require(arb_is_finite(log_ctp), "Arb log(Ctp) is not finite");

    arb_exp(ctp, log_ctp, precision);
    require(arb_is_finite(ctp) && arb_is_positive(ctp),
            "Arb exp(log(Ctp)) is not finite and positive");
    // Four is an exact integer multiplier.
    arb_mul_ui(c6, ctp, 4, precision);
    require(arb_is_finite(c6) && arb_is_positive(c6),
            "Arb C6 is not finite and positive");
}

void run_self_tests(ulong K, ulong T, slong precision, const arb_t c6,
                    const ExportedInterval& c6_interval,
                    bool& precision_overlap) {
    require(mobius(1) == 1, "mu(1) self-test failed");
    require(mobius(13) == -1, "mu(prime) self-test failed");
    require(mobius(49) == 0, "mu(square) self-test failed");
    require(mobius(6) == 1, "mu(product of distinct primes) self-test failed");

    require(mobius_cutoff(2, 128) == 64, "M_2 self-test failed");
    require(mobius_cutoff(3, 128) == 42, "M_3 self-test failed");
    require(mobius_cutoff(7, 128) == 18, "M_7 self-test failed");
    require(mobius_cutoff(64, 128) == 2, "M_64 self-test failed");
    require(mobius_cutoff(72, 128) == 1, "M_72 self-test failed");

    for (ulong s : {2UL, 3UL, 12UL}) {
        ArbValue zeta;
        ArbValue zeta_minus_one;
        arb_zeta_ui(zeta.value, s, precision);
        arb_sub_ui(zeta_minus_one.value, zeta.value, 1, precision);
        require(arb_is_positive(zeta_minus_one.value),
                "zeta(s)-1 positivity self-test failed");
    }

    ExportedInterval checked;
    export_interval(c6, checked);
    require(compare_dyadic(checked.lower.numerator, checked.lower.exponent2,
                           checked.upper.numerator,
                           checked.upper.exponent2) <= 0,
            "exact Arb dyadic ordering self-test failed");
    require(compare_dyadic(checked.width.numerator, checked.width.exponent2,
                           c6_interval.width.numerator,
                           c6_interval.width.exponent2) == 0,
            "Arb width export self-test failed");

    FmpqValue outer_72;
    FmpqValue outer_144;
    set_outer_tail(outer_72.value, 72);
    set_outer_tail(outer_144.value, 144);
    require(fmpq_cmp(outer_144.value, outer_72.value) < 0,
            "outer-tail monotonicity self-test failed");

    FmpqValue inner_128;
    FmpqValue inner_256;
    set_inner_tail(inner_128.value, K, 128);
    set_inner_tail(inner_256.value, K, 256);
    require(fmpq_cmp(inner_256.value, inner_128.value) < 0,
            "inner-tail T monotonicity self-test failed");

    ArbValue high_log;
    ArbValue high_ctp;
    ArbValue high_c6;
    FmpqValue high_outer;
    FmpqValue high_inner;
    compute_certificate(K, T, precision + 128, high_log.value, high_ctp.value,
                        high_c6.value, high_outer.value, high_inner.value);
    ExportedInterval high_interval;
    export_interval(high_c6.value, high_interval);
    precision_overlap = interval_overlaps(c6_interval, high_interval) &&
                        arb_overlaps(c6, high_c6.value);
    require(precision_overlap,
            "increasing Arb precision invalidated the prior enclosure");
}

void write_dyadic(std::ostream& out, const ExactDyadic& value) {
    out << "{\"numerator\":\"" << fmpz_text(value.numerator)
        << "\",\"exponent2\":\"" << fmpz_text(value.exponent2)
        << "\"}";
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

void write_rational_bound(std::ostream& out, const fmpq_t bound) {
    out << "{\"lower\":{\"numerator\":\"0\",\"denominator\":\"1\"},"
           "\"upper_rational\":{\"numerator\":\""
        << fmpz_text(fmpq_numref(bound)) << "\",\"denominator\":\""
        << fmpz_text(fmpq_denref(bound)) << "\"}}";
}

void write_bool(std::ostream& out, bool value) { out << (value ? "true" : "false"); }

void write_certificate(const std::string& path, ulong initial_K,
                       ulong initial_T, slong initial_precision, ulong K,
                       ulong T, slong precision, const std::vector<std::string>& refinements,
                       const fmpq_t outer_tail, const fmpq_t inner_tail,
                       const ExportedInterval& log_interval,
                       const ExportedInterval& ctp_interval,
                       const ExportedInterval& c6_interval,
                       bool width_pass, bool precision_overlap) {
    std::ofstream out(path);
    require(out.good(), "cannot open Arb certificate output");
    out << "{\n"
           "  \"schema\": \"audit-002-e1-c6-certificate-v1\",\n"
           "  \"status\": \"PASS\",\n"
           "  \"normalization\": \"C6 = 4 * Ctp\",\n"
           "  \"identity\": \"Ctp = product over primes p > 2 of (1 - 1/(p-1)^2)\",\n"
           "  \"initial_parameters\": {\n"
        << "    \"K\": " << initial_K << ",\n"
        << "    \"T\": " << initial_T << ",\n"
        << "    \"arb_precision_bits\": " << initial_precision << "\n"
           "  },\n"
           "  \"final_parameters\": {\n"
        << "    \"K\": " << K << ",\n"
        << "    \"T\": " << T << ",\n"
        << "    \"arb_precision_bits\": " << precision << "\n"
           "  },\n"
           "  \"dependency_identities\": {\n"
           "    \"flint\": {\"version\": \"3.6.0\", \"commit\": \"8d5454b96761fafe4d5a9da76a369a602f500f49\", \"tree\": \"18d57417a96227b27dd5336881403dee6fdc851b\", \"release_archive_sha256\": \"b95e2c7792f5eea4a1c8d2d42c4098434756832e57a094b295eb5dfdc9b4c36b\"},\n"
           "    \"mpfr\": {\"version\": \"4.2.2\", \"archive_sha256\": \"b67ba0383ef7e8a8563734e2e889ef5ec3c3b898a01d00fa0a6869ad81c6ce01\"},\n"
           "    \"gmp\": {\"version\": \"6.3.0\", \"archive_sha256\": \"a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898\"}\n"
           "  },\n"
           "  \"outer_tail_enclosure\": ";
    write_rational_bound(out, outer_tail);
    out << ",\n  \"aggregate_inner_tail_enclosure\": ";
    write_rational_bound(out, inner_tail);
    out << ",\n  \"log_Ctp_enclosure\": ";
    write_interval(out, log_interval);
    out << ",\n  \"Ctp_enclosure\": ";
    write_interval(out, ctp_interval);
    out << ",\n  \"C6_enclosure\": ";
    write_interval(out, c6_interval);
    out << ",\n  \"width_le_2^-40\": ";
    write_bool(out, width_pass);
    out << ",\n  \"self_tests\": {\n"
           "    \"mobius_values\": true,\n"
           "    \"M_k_schedule\": true,\n"
           "    \"zeta_minus_one_positive\": true,\n"
           "    \"ordered_arb_intervals\": true,\n"
           "    \"exact_dyadic_ordering\": true,\n"
           "    \"outer_tail_monotone_in_K\": true,\n"
           "    \"inner_tail_monotone_in_T\": true,\n"
           "    \"increased_precision_overlap\": ";
    write_bool(out, precision_overlap);
    out << "\n  },\n  \"refinements\": [";
    for (std::size_t i = 0; i < refinements.size(); ++i) {
        if (i != 0) {
            out << ",";
        }
        out << "\"" << refinements[i] << "\"";
    }
    out << "],\n"
           "  \"source_identity\": {\n"
           "    \"source_path\": \"audit/computational/src/certify_c6.cpp\",\n"
           "    \"implementation\": \"fresh E1 Arb implementation; exact rational coefficients and tails\",\n"
           "    \"reproduction_command\": \"clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -I.build/audit-002/install/flint-3.6.0/include -I.build/audit-002/install/mpfr-4.2.2/include -I.build/audit-002/install/gmp-6.3.0/include audit/computational/src/certify_c6.cpp -L.build/audit-002/install/flint-3.6.0/lib -L.build/audit-002/install/mpfr-4.2.2/lib -L.build/audit-002/install/gmp-6.3.0/lib -lflint -lmpfr -lgmp -lm -pthread -o .build/audit-002/bin/certify_c6_arb && .build/audit-002/bin/certify_c6_arb\",\n"
           "    \"input_files\": []\n"
           "  },\n"
           "  \"historical_decimal_consumed\": false,\n"
           "  \"historical_code_consumed\": false\n"
           "}\n";
    require(out.good(), "failed while writing Arb certificate output");
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const std::string output_path =
            argc > 1 ? argv[1]
                     : "audit/computational/data/C6_CERTIFICATE.json";
        ulong K = kInitialK;
        ulong T = kInitialT;
        slong precision = kInitialPrecision;
        std::vector<std::string> refinements;
        bool width_pass = false;

        ArbValue log_ctp;
        ArbValue ctp;
        ArbValue c6;
        FmpqValue outer_tail;
        FmpqValue inner_tail;
        ExportedInterval c6_interval;

        for (int attempt = 0; attempt < 8; ++attempt) {
            compute_certificate(K, T, precision, log_ctp.value, ctp.value,
                                c6.value, outer_tail.value, inner_tail.value);
            export_interval(c6.value, c6_interval);
            width_pass = dyadic_le_power_of_two(c6_interval.width,
                                                kWidthExponent);
            if (width_pass) {
                break;
            }

            ArbValue higher_log;
            ArbValue higher_ctp;
            ArbValue higher_c6;
            FmpqValue higher_outer;
            FmpqValue higher_inner;
            const slong higher_precision = precision * 2;
            compute_certificate(K, T, higher_precision, higher_log.value,
                                higher_ctp.value, higher_c6.value,
                                higher_outer.value, higher_inner.value);
            ExportedInterval higher_interval;
            export_interval(higher_c6.value, higher_interval);
            if (compare_dyadic(higher_interval.width.numerator,
                               higher_interval.width.exponent2,
                               c6_interval.width.numerator,
                               c6_interval.width.exponent2) < 0) {
                refinements.push_back("rounding-dominated refinement: precision " +
                                     std::to_string(precision) + " -> " +
                                     std::to_string(higher_precision));
                precision = higher_precision;
            } else if (T < 1024) {
                refinements.push_back("analytic-tail-dominated refinement: T " +
                                     std::to_string(T) + " -> " +
                                     std::to_string(T * 2));
                T *= 2;
            } else {
                refinements.push_back("analytic-tail-dominated refinement: K " +
                                     std::to_string(K) + " -> " +
                                     std::to_string(K * 2));
                K *= 2;
            }
        }

        require(width_pass, "C6 width did not meet 2^-40 after refinements");
        ExportedInterval log_interval;
        ExportedInterval ctp_interval;
        export_interval(log_ctp.value, log_interval);
        export_interval(ctp.value, ctp_interval);
        bool precision_overlap = false;
        run_self_tests(K, T, precision, c6.value, c6_interval,
                       precision_overlap);

        write_certificate(output_path, kInitialK, kInitialT, kInitialPrecision,
                          K, T, precision, refinements, outer_tail.value,
                          inner_tail.value, log_interval, ctp_interval,
                          c6_interval, width_pass, precision_overlap);

        std::cout << "ARB_C6_STATUS=PASS\n"
                  << "K=" << K << " T=" << T
                  << " precision_bits=" << precision << '\n'
                  << "C6_INTERVAL_LOWER=";
        write_dyadic(std::cout, c6_interval.lower);
        std::cout << "\nC6_INTERVAL_UPPER=";
        write_dyadic(std::cout, c6_interval.upper);
        std::cout << "\nC6_WIDTH=";
        write_dyadic(std::cout, c6_interval.width);
        std::cout << "\nC6_WIDTH_LE_2^-40=" << (width_pass ? "true" : "false")
                  << "\nCERTIFICATE=" << output_path << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "ARB_C6_STATUS=FAIL " << error.what() << '\n';
        return 1;
    }
}
