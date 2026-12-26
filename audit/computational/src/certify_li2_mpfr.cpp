#include "certify_li2.hpp"

#include <algorithm>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <string>

#include <gmp.h>
#include <mpfr.h>

namespace audit002_e3 {
namespace {

struct MpzValue {
    mpz_t value;
    MpzValue() { mpz_init(value); }
    ~MpzValue() { mpz_clear(value); }
    MpzValue(const MpzValue&) = delete;
    MpzValue& operator=(const MpzValue&) = delete;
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

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

void check_interval(const MpInterval& value, const std::string& label) {
    require(mpfr_number_p(value.lower.value) &&
                mpfr_number_p(value.upper.value),
            label + " is not finite");
    require(mpfr_cmp(value.lower.value, value.upper.value) <= 0,
            label + " interval is inverted");
}

std::string mpz_text(const mpz_t value) {
    char* raw = mpz_get_str(nullptr, 10, value);
    require(raw != nullptr, "mpz_get_str returned null");
    std::string result(raw);
    std::free(raw);
    return result;
}

void set_exact_dyadic(MpInterval& result, const Dyadic& value,
                      const std::string& label) {
    MpzValue numerator;
    require(mpz_set_str(numerator.value, value.numerator.c_str(), 10) == 0,
            label + " numerator is not decimal");
    mpfr_set_z(result.lower.value, numerator.value, MPFR_RNDD);
    mpfr_set_z(result.upper.value, numerator.value, MPFR_RNDU);
    mpfr_mul_2si(result.lower.value, result.lower.value, value.exponent2,
                 MPFR_RNDD);
    mpfr_mul_2si(result.upper.value, result.upper.value, value.exponent2,
                 MPFR_RNDU);
    check_interval(result, label);
}

void set_exact_u64(MpInterval& result, u64 value, const std::string& label) {
    require(value <= std::numeric_limits<unsigned long>::max(),
            label + " does not fit MPFR unsigned input");
    mpfr_set_ui(result.lower.value, static_cast<unsigned long>(value),
                MPFR_RNDD);
    mpfr_set_ui(result.upper.value, static_cast<unsigned long>(value),
                MPFR_RNDU);
    check_interval(result, label);
}

void set_zero(MpInterval& result) {
    mpfr_set_zero(result.lower.value, 0);
    mpfr_set_zero(result.upper.value, 0);
}

void subtract(MpInterval& result, const MpInterval& left,
              const MpInterval& right) {
    mpfr_sub(result.lower.value, left.lower.value, right.upper.value,
             MPFR_RNDD);
    mpfr_sub(result.upper.value, left.upper.value, right.lower.value,
             MPFR_RNDU);
    check_interval(result, "MPFR subtraction");
}

void multiply(MpInterval& result, const MpInterval& left,
              const MpInterval& right) {
    const mpfr_prec_t precision = mpfr_get_prec(result.lower.value);
    MpfrValue lower_products[4]{MpfrValue(precision), MpfrValue(precision),
                                MpfrValue(precision), MpfrValue(precision)};
    MpfrValue upper_products[4]{MpfrValue(precision), MpfrValue(precision),
                                MpfrValue(precision), MpfrValue(precision)};
    const mpfr_srcptr left_endpoints[2] = {left.lower.value, left.upper.value};
    const mpfr_srcptr right_endpoints[2] = {right.lower.value,
                                            right.upper.value};
    int index = 0;
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            mpfr_mul(lower_products[index].value, left_endpoints[i],
                     right_endpoints[j], MPFR_RNDD);
            mpfr_mul(upper_products[index].value, left_endpoints[i],
                     right_endpoints[j], MPFR_RNDU);
            ++index;
        }
    }
    mpfr_set(result.lower.value, lower_products[0].value, MPFR_RNDD);
    mpfr_set(result.upper.value, upper_products[0].value, MPFR_RNDU);
    for (int i = 1; i < 4; ++i) {
        if (mpfr_cmp(lower_products[i].value, result.lower.value) < 0) {
            mpfr_set(result.lower.value, lower_products[i].value, MPFR_RNDD);
        }
        if (mpfr_cmp(upper_products[i].value, result.upper.value) > 0) {
            mpfr_set(result.upper.value, upper_products[i].value, MPFR_RNDU);
        }
    }
    check_interval(result, "MPFR multiplication");
}

void divide(MpInterval& result, const MpInterval& numerator,
            const MpInterval& denominator) {
    require(mpfr_cmp_ui(denominator.lower.value, 0) > 0,
            "MPFR division denominator is not positive");
    const mpfr_prec_t precision = mpfr_get_prec(result.lower.value);
    MpfrValue lower_quotients[4]{MpfrValue(precision), MpfrValue(precision),
                                 MpfrValue(precision), MpfrValue(precision)};
    MpfrValue upper_quotients[4]{MpfrValue(precision), MpfrValue(precision),
                                 MpfrValue(precision), MpfrValue(precision)};
    const mpfr_srcptr numerator_endpoints[2] = {numerator.lower.value,
                                                numerator.upper.value};
    const mpfr_srcptr denominator_endpoints[2] = {denominator.lower.value,
                                                  denominator.upper.value};
    int index = 0;
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            mpfr_div(lower_quotients[index].value, numerator_endpoints[i],
                     denominator_endpoints[j], MPFR_RNDD);
            mpfr_div(upper_quotients[index].value, numerator_endpoints[i],
                     denominator_endpoints[j], MPFR_RNDU);
            ++index;
        }
    }
    mpfr_set(result.lower.value, lower_quotients[0].value, MPFR_RNDD);
    mpfr_set(result.upper.value, upper_quotients[0].value, MPFR_RNDU);
    for (int i = 1; i < 4; ++i) {
        if (mpfr_cmp(lower_quotients[i].value, result.lower.value) < 0) {
            mpfr_set(result.lower.value, lower_quotients[i].value, MPFR_RNDD);
        }
        if (mpfr_cmp(upper_quotients[i].value, result.upper.value) > 0) {
            mpfr_set(result.upper.value, upper_quotients[i].value, MPFR_RNDU);
        }
    }
    check_interval(result, "MPFR division");
}

void log_interval(MpInterval& result, u64 x, long precision_bits) {
    MpInterval exact_x(static_cast<mpfr_prec_t>(precision_bits));
    set_exact_u64(exact_x, x, "MPFR log input");
    mpfr_log(result.lower.value, exact_x.lower.value, MPFR_RNDD);
    mpfr_log(result.upper.value, exact_x.upper.value, MPFR_RNDU);
    check_interval(result, "MPFR log");
}

void ei_interval(MpInterval& result, const MpInterval& input) {
    mpfr_eint(result.lower.value, input.lower.value, MPFR_RNDD);
    mpfr_eint(result.upper.value, input.upper.value, MPFR_RNDU);
    check_interval(result, "MPFR eint");
}

void li2_raw(MpInterval& result, u64 x, long precision_bits) {
    require(precision_bits > 0, "MPFR precision must be positive");
    require(x >= 2, "MPFR Li2 input must be at least 2");
    if (x == 2) {
        set_zero(result);
        return;
    }
    const mpfr_prec_t precision = static_cast<mpfr_prec_t>(precision_bits);
    MpInterval log_x(precision);
    log_interval(log_x, x, precision_bits);
    MpInterval exact_x(precision);
    set_exact_u64(exact_x, x, "MPFR Li2 input");
    MpInterval quotient_x(precision);
    divide(quotient_x, exact_x, log_x);
    MpInterval ei_x(precision);
    ei_interval(ei_x, log_x);
    MpInterval f_x(precision);
    subtract(f_x, ei_x, quotient_x);

    MpInterval log_two(precision);
    log_interval(log_two, 2, precision_bits);
    MpInterval exact_two(precision);
    set_exact_u64(exact_two, 2, "MPFR Li2 anchor");
    MpInterval quotient_two(precision);
    divide(quotient_two, exact_two, log_two);
    MpInterval ei_two(precision);
    ei_interval(ei_two, log_two);
    MpInterval f_two(precision);
    subtract(f_two, ei_two, quotient_two);
    subtract(result, f_x, f_two);
    require(mpfr_cmp_ui(result.lower.value, 0) >= 0,
            "MPFR Li2 interval has a negative lower endpoint");
}

Interval export_interval(const MpInterval& value, const std::string& label) {
    check_interval(value, label);
    MpzValue lower;
    MpzValue upper;
    const mpfr_exp_t lower_exp =
        mpfr_get_z_2exp(lower.value, value.lower.value);
    const mpfr_exp_t upper_exp =
        mpfr_get_z_2exp(upper.value, value.upper.value);
    require(lower_exp <= std::numeric_limits<long>::max() &&
                lower_exp >= std::numeric_limits<long>::min() &&
                upper_exp <= std::numeric_limits<long>::max() &&
                upper_exp >= std::numeric_limits<long>::min(),
            label + " dyadic exponent does not fit long");
    Interval result;
    result.lower.numerator = mpz_text(lower.value);
    result.lower.exponent2 = static_cast<long>(lower_exp);
    result.upper.numerator = mpz_text(upper.value);
    result.upper.exponent2 = static_cast<long>(upper_exp);
    return result;
}

Interval li2_interval(u64 x, long precision_bits) {
    MpInterval value(static_cast<mpfr_prec_t>(precision_bits));
    li2_raw(value, x, precision_bits);
    return export_interval(value, "MPFR Li2");
}

Interval derivative_interval(u64 x, const C6Bounds& c6,
                             long precision_bits) {
    const mpfr_prec_t precision = static_cast<mpfr_prec_t>(precision_bits);
    MpInterval c6_lower(precision);
    set_exact_dyadic(c6_lower, c6.lower, "MPFR C6 lower endpoint");
    MpInterval log_x(precision);
    log_interval(log_x, x, precision_bits);
    MpInterval log_square(precision);
    multiply(log_square, log_x, log_x);
    MpInterval derivative(precision);
    divide(derivative, c6_lower, log_square);
    return export_interval(derivative, "MPFR derivative");
}

}  // namespace

Interval mpfr_li2(u64 x, long precision_bits) {
    return li2_interval(x, precision_bits);
}

Interval mpfr_derivative_from_c6_lower(u64 x, const C6Bounds& c6,
                                       long precision_bits) {
    return derivative_interval(x, c6, precision_bits);
}

DiscrepancyResult mpfr_discrepancy(u64 event, u64 cumulative_count,
                                   const C6Bounds& c6, long precision_bits) {
    const mpfr_prec_t precision = static_cast<mpfr_prec_t>(precision_bits);
    MpInterval li2(precision);
    li2_raw(li2, event, precision_bits);
    MpInterval c6_lower(precision);
    MpInterval c6_upper(precision);
    set_exact_dyadic(c6_lower, c6.lower, "MPFR C6 lower endpoint");
    set_exact_dyadic(c6_upper, c6.upper, "MPFR C6 upper endpoint");

    MpInterval h_lower(precision);
    MpInterval h_upper(precision);
    multiply(h_lower, c6_lower, li2);
    multiply(h_upper, c6_upper, li2);
    MpInterval count(precision);
    set_exact_u64(count, cumulative_count, "MPFR cumulative count");
    MpInterval d_lower(precision);
    MpInterval d_upper(precision);
    subtract(d_lower, count, h_upper);
    subtract(d_upper, count, h_lower);

    DiscrepancyResult result;
    result.li2 = export_interval(li2, "MPFR Li2");
    const Interval lower = export_interval(d_lower, "MPFR discrepancy lower");
    const Interval upper = export_interval(d_upper, "MPFR discrepancy upper");
    result.discrepancy.lower = lower.lower;
    result.discrepancy.upper = upper.upper;
    return result;
}

}  // namespace audit002_e3
