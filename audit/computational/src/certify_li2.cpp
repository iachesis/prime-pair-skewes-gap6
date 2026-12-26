#include "certify_li2.hpp"

#include <algorithm>
#include <limits>
#include <stdexcept>
#include <string>

#include <flint/arb.h>
#include <flint/arb_hypgeom.h>
#include <flint/flint.h>
#include <flint/fmpz.h>

namespace audit002_e3 {
namespace {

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

void set_fmpz_decimal(fmpz_t target, const std::string& text,
                      const std::string& label) {
    require(!text.empty(), label + " is empty");
    require(fmpz_set_str(target, text.c_str(), 10) == 0,
            label + " is not a decimal integer");
}

void set_exact_dyadic(arb_t target, const Dyadic& value,
                      const std::string& label) {
    FmpzValue numerator;
    FmpzValue exponent;
    set_fmpz_decimal(numerator.value, value.numerator, label + " numerator");
    fmpz_set_si(exponent.value, value.exponent2);
    arb_set_fmpz_2exp(target, numerator.value, exponent.value);
}

Dyadic dyadic_from_interval_endpoint(const fmpz_t numerator,
                                     const fmpz_t exponent) {
    require(fmpz_fits_si(exponent), "Arb dyadic exponent does not fit long");
    Dyadic result;
    result.numerator = fmpz_text(numerator);
    result.exponent2 = static_cast<long>(fmpz_get_si(exponent));
    return result;
}

Interval export_interval(const arb_t value, const std::string& label) {
    require(arb_is_finite(value), label + " is not finite");
    FmpzValue lower;
    FmpzValue upper;
    FmpzValue exponent;
    arb_get_interval_fmpz_2exp(lower.value, upper.value, exponent.value,
                               value);
    require(fmpz_cmp(lower.value, upper.value) <= 0,
            label + " interval is inverted");
    Interval result;
    result.lower = dyadic_from_interval_endpoint(lower.value, exponent.value);
    result.upper = dyadic_from_interval_endpoint(upper.value, exponent.value);
    return result;
}

void set_exact_u64(arb_t target, u64 value, const std::string& label) {
    require(value <= std::numeric_limits<ulong>::max(),
            label + " does not fit Arb unsigned input");
    arb_set_ui(target, static_cast<ulong>(value));
}

void li2_raw(arb_t result, u64 x, long precision_bits) {
    require(precision_bits > 0, "Arb precision must be positive");
    require(x >= 2, "Li2 input must be at least 2");
    if (x == 2) {
        arb_zero(result);
        return;
    }

    ArbValue exact_x;
    set_exact_u64(exact_x.value, x, "Li2 input");
    ArbValue log_x;
    arb_log(log_x.value, exact_x.value, precision_bits);
    require(arb_is_finite(log_x.value) && arb_is_positive(log_x.value),
            "Li2 log interval is not finite and positive");

    ArbValue ei_x;
    arb_hypgeom_ei(ei_x.value, log_x.value, precision_bits);
    require(arb_is_finite(ei_x.value), "Li2 Ei interval is not finite");
    ArbValue quotient_x;
    arb_div(quotient_x.value, exact_x.value, log_x.value, precision_bits);
    require(arb_is_finite(quotient_x.value),
            "Li2 x/log(x) interval is not finite");
    ArbValue f_x;
    arb_sub(f_x.value, ei_x.value, quotient_x.value, precision_bits);

    ArbValue exact_two;
    set_exact_u64(exact_two.value, 2, "Li2 anchor");
    ArbValue log_two;
    arb_log(log_two.value, exact_two.value, precision_bits);
    ArbValue ei_two;
    arb_hypgeom_ei(ei_two.value, log_two.value, precision_bits);
    ArbValue quotient_two;
    arb_div(quotient_two.value, exact_two.value, log_two.value,
            precision_bits);
    ArbValue f_two;
    arb_sub(f_two.value, ei_two.value, quotient_two.value, precision_bits);
    arb_sub(result, f_x.value, f_two.value, precision_bits);
    require(arb_is_finite(result), "Li2 result is not finite");
    require(!arb_is_negative(result), "Li2 result is negative");
}

Interval li2_interval(u64 x, long precision_bits) {
    ArbValue value;
    li2_raw(value.value, x, precision_bits);
    return export_interval(value.value, "Arb Li2");
}

Interval derivative_interval(u64 x, const C6Bounds& c6,
                             long precision_bits) {
    require(x >= 2, "derivative input must be at least 2");
    ArbValue c6_lower;
    set_exact_dyadic(c6_lower.value, c6.lower, "C6 lower endpoint");
    require(arb_is_positive(c6_lower.value),
            "C6 lower endpoint is not positive");
    ArbValue exact_x;
    set_exact_u64(exact_x.value, x, "derivative input");
    ArbValue log_x;
    arb_log(log_x.value, exact_x.value, precision_bits);
    require(arb_is_finite(log_x.value) && arb_is_positive(log_x.value),
            "derivative log interval is not finite and positive");
    ArbValue log_square;
    arb_mul(log_square.value, log_x.value, log_x.value, precision_bits);
    require(arb_is_finite(log_square.value) && arb_is_positive(log_square.value),
            "derivative log square is not finite and positive");
    ArbValue derivative;
    arb_div(derivative.value, c6_lower.value, log_square.value,
            precision_bits);
    require(arb_is_finite(derivative.value) && arb_is_positive(derivative.value),
            "derivative interval is not finite and positive");
    return export_interval(derivative.value, "Arb derivative");
}

Interval h_lower_interval(u64 x, const C6Bounds& c6,
                          long precision_bits) {
    const Interval li2 = li2_interval(x, precision_bits);
    ArbValue c6_lower;
    set_exact_dyadic(c6_lower.value, c6.lower, "C6 lower endpoint");
    ArbValue li2_lower;
    set_exact_dyadic(li2_lower.value, li2.lower, "Li2 lower endpoint");
    ArbValue product;
    arb_mul(product.value, c6_lower.value, li2_lower.value, precision_bits);
    require(arb_is_finite(product.value), "H lower product is not finite");
    return export_interval(product.value, "Arb H lower");
}

}  // namespace

Interval arb_li2(u64 x, long precision_bits) {
    return li2_interval(x, precision_bits);
}

Interval arb_derivative_from_c6_lower(u64 x, const C6Bounds& c6,
                                      long precision_bits) {
    return derivative_interval(x, c6, precision_bits);
}

Interval arb_h_lower_from_c6_lower(u64 x, const C6Bounds& c6,
                                   long precision_bits) {
    return h_lower_interval(x, c6, precision_bits);
}

DiscrepancyResult arb_discrepancy(u64 event, u64 cumulative_count,
                                  const C6Bounds& c6, long precision_bits) {
    const Interval li2 = li2_interval(event, precision_bits);
    ArbValue c6_lower;
    ArbValue c6_upper;
    set_exact_dyadic(c6_lower.value, c6.lower, "C6 lower endpoint");
    set_exact_dyadic(c6_upper.value, c6.upper, "C6 upper endpoint");
    ArbValue li2_lower;
    ArbValue li2_upper;
    set_exact_dyadic(li2_lower.value, li2.lower, "Li2 lower endpoint");
    set_exact_dyadic(li2_upper.value, li2.upper, "Li2 upper endpoint");

    ArbValue h_lower;
    ArbValue h_upper;
    arb_mul(h_lower.value, c6_lower.value, li2_lower.value, precision_bits);
    arb_mul(h_upper.value, c6_upper.value, li2_upper.value, precision_bits);
    require(arb_is_finite(h_lower.value) && arb_is_finite(h_upper.value),
            "H discrepancy products are not finite");

    ArbValue count;
    set_exact_u64(count.value, cumulative_count, "cumulative count");
    ArbValue lower;
    ArbValue upper;
    arb_sub(lower.value, count.value, h_upper.value, precision_bits);
    arb_sub(upper.value, count.value, h_lower.value, precision_bits);
    const Interval discrepancy_lower =
        export_interval(lower.value, "Arb discrepancy lower");
    const Interval discrepancy_upper =
        export_interval(upper.value, "Arb discrepancy upper");
    require(discrepancy_lower.lower.exponent2 ==
                discrepancy_lower.upper.exponent2,
            "internal Arb lower discrepancy endpoint exponent mismatch");
    require(discrepancy_upper.lower.exponent2 ==
                discrepancy_upper.upper.exponent2,
            "internal Arb upper discrepancy endpoint exponent mismatch");

    DiscrepancyResult result;
    result.li2 = li2;
    result.discrepancy.lower = discrepancy_lower.lower;
    result.discrepancy.upper = discrepancy_upper.upper;
    return result;
}

}  // namespace audit002_e3
