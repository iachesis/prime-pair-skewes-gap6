#ifndef AUDIT002_E3_CERTIFY_LI2_HPP
#define AUDIT002_E3_CERTIFY_LI2_HPP

#include <cstdint>
#include <string>

namespace audit002_e3 {

using u64 = std::uint64_t;

struct Dyadic {
    std::string numerator;
    long exponent2 = 0;
};

struct Interval {
    Dyadic lower;
    Dyadic upper;
};

struct C6Bounds {
    Dyadic lower;
    Dyadic upper;
};

struct DiscrepancyResult {
    Interval li2;
    Interval discrepancy;
};

Interval arb_li2(u64 x, long precision_bits);
Interval arb_derivative_from_c6_lower(u64 x, const C6Bounds& c6,
                                      long precision_bits);
Interval arb_h_lower_from_c6_lower(u64 x, const C6Bounds& c6,
                                   long precision_bits);
DiscrepancyResult arb_discrepancy(u64 event, u64 cumulative_count,
                                  const C6Bounds& c6, long precision_bits);

Interval mpfr_li2(u64 x, long precision_bits);
Interval mpfr_derivative_from_c6_lower(u64 x, const C6Bounds& c6,
                                       long precision_bits);
DiscrepancyResult mpfr_discrepancy(u64 event, u64 cumulative_count,
                                   const C6Bounds& c6, long precision_bits);

}  // namespace audit002_e3

#endif
