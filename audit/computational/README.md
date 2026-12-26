# Independent computational audit

This audit independently enumerates fixed-gap-6 pairs and certifies the
coefficient and discrepancy bounds needed to locate the first positive
crossing. This calculation is independent of the
[Lean formalization](../../README.md).

A pair has prime members `p` and `p + 6`, with no consecutiveness condition.
Counting includes the lower member at the cutoff. The independent enumeration
finds the candidate **(349018493647, 349018493653)** with inclusive count
**1416008996**. Its immediately preceding pair is
**(349018493563, 349018493569)** with count **1416008995**. The saved
[boundary record](data/enumeration/final_boundary.json) and
[boundary certificates](data/boundary_certificate.json) hold these values and their
signs and primality tests.

## Why the certificates suffice

For `C₆ = 4 ∏_{q>2}(1 - 1/(q-1)²)` and
`Li₂(x) = ∫₂ˣ dt/(log t)²`, let `H(x) = C₆ Li₂(x)` and
`D₆(x) = π₆(x) - H(x)`. The [mathematical basis](MATHEMATICS.md) derives the
gap-six normalization, positive coefficient, zeta–Möbius coefficient
enclosure, `Li₂` identity, and the exact integer block inequality.

The coefficient certificate encloses `C₆` between
`199521666075239595394029 × 2^-76` and
`199521666075240788984601 × 2^-76`. Arb and an independently implemented
directed MPFR calculation overlap. The complete primesieve pass covers
`[2, 349018493648)` in 2,601 generation chunks and 20,804 audit blocks;
two pair reducers agree on each chunk. The block summaries and chunk records
are [saved here](data/enumeration/).

For every earlier pair event, decreasing `H'` gives a lower slope bound and
an exact integer upper bound on discrepancy over its block. Of the 20,804
coarse blocks, 20,795 pass directly. Refinement and direct interval checks
cover the rest: 47 earlier events receive direct checks, the analytic
certificates cover 1,416,008,948 events, and all **1,416,008,995** earlier
events are covered with none unresolved. The large
[block certificate](data/block_certificate.csv),
[refinements](data/refinements.csv),
[slope checks](data/slope_validation.csv) and
[direct intervals](data/direct_event_intervals.csv) give the bounds for each case.

Four exhaustive trial-division scans establish primality of the two pairs'
members. A local scan finds no intervening gap-6 pair. The predecessor's
Arb discrepancy interval is strictly negative, while the candidate's is
strictly positive; directed MPFR intervals overlap both. See the
[primality](data/boundary_primality.csv),
[adjacency](data/local_adjacency.csv) and
[discrepancy](data/boundary_discrepancy.csv) records. Since `H` increases
between pair events and the exact count is constant there, a positive
discrepancy cannot first appear between events.

## Files and checks

`src/` contains the independent C++ enumerator and Arb/MPFR certifiers.
`data/` holds their saved numerical outputs, including the large CSV
certificates. `execution_parameters.json` specifies the counting ranges and
integer scale; `TOOL_VERSIONS.json` records the numerical dependencies and
their source identities.
The commands below use the current source layout. Run them in a disposable
copy because the programs write to `audit/computational/data/`. Install
the exact dependency versions recorded in `TOOL_VERSIONS.json`, set the four
prefix variables below to those installations, and ensure the runtime loader can
resolve their libraries. Work from the root of a fresh copy. The enumerator
will not overwrite its output files, so the first two commands after the
compiler settings put the supplied enumeration aside. If the sieve stops
before it writes any output files, run the same executable again in that
directory to reuse its completed chunks.

The two coefficient JSON files record the paths and commands used for the
original calculation. Use the commands below for this package.

The MPFR comparison uses the integer type `uintmax_t`. The option
`-include stdint.h` makes its declaration available with GCC and Clang.

```sh
export PRIMESIEVE_PREFIX=/path/to/primesieve-12.15
export FLINT_PREFIX=/path/to/flint-3.6.0
export MPFR_PREFIX=/path/to/mpfr-4.2.2
export GMP_PREFIX=/path/to/gmp-6.3.0
CXX="${CXX:-clang++}"

mkdir -p .build/computational
mv audit/computational/data/enumeration .build/saved-enumeration

"$CXX" -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  -I"$FLINT_PREFIX/include" -I"$MPFR_PREFIX/include" -I"$GMP_PREFIX/include" \
  audit/computational/src/certify_c6.cpp \
  -L"$FLINT_PREFIX/lib" -L"$MPFR_PREFIX/lib" -L"$GMP_PREFIX/lib" \
  -lflint -lmpfr -lgmp -lm -pthread -o .build/computational/certify_c6_arb
.build/computational/certify_c6_arb audit/computational/data/C6_CERTIFICATE.json

"$CXX" -include stdint.h -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  -I"$MPFR_PREFIX/include" -I"$GMP_PREFIX/include" \
  audit/computational/src/certify_c6_mpfr.cpp \
  -L"$MPFR_PREFIX/lib" -L"$GMP_PREFIX/lib" \
  -lmpfr -lgmp -lm -o .build/computational/certify_c6_mpfr
.build/computational/certify_c6_mpfr \
  audit/computational/data/C6_CROSSCHECK.json \
  audit/computational/data/C6_CERTIFICATE.json

"$CXX" -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  -I"$PRIMESIEVE_PREFIX/include" -I"$FLINT_PREFIX/include" \
  -I"$MPFR_PREFIX/include" -I"$GMP_PREFIX/include" \
  audit/computational/src/enumerate_gap6.cpp \
  -L"$PRIMESIEVE_PREFIX/lib" -L"$FLINT_PREFIX/lib" \
  -L"$MPFR_PREFIX/lib" -L"$GMP_PREFIX/lib" \
  -lprimesieve -lflint -lmpfr -lgmp -lm -pthread \
  -o .build/computational/enumerate_gap6
.build/computational/enumerate_gap6 --small-range-smoke
.build/computational/enumerate_gap6

"$CXX" -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  -I"$PRIMESIEVE_PREFIX/include" -I"$FLINT_PREFIX/include" \
  -I"$MPFR_PREFIX/include" -I"$GMP_PREFIX/include" \
  audit/computational/src/certify_li2.cpp \
  audit/computational/src/certify_li2_mpfr.cpp \
  audit/computational/src/certify_minimality.cpp \
  -L"$PRIMESIEVE_PREFIX/lib" -L"$FLINT_PREFIX/lib" \
  -L"$MPFR_PREFIX/lib" -L"$GMP_PREFIX/lib" \
  -lflint -lmpfr -lgmp -lprimesieve -lm -pthread \
  -o .build/computational/certify_minimality
.build/computational/certify_minimality

"$CXX" -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  -I"$FLINT_PREFIX/include" -I"$MPFR_PREFIX/include" -I"$GMP_PREFIX/include" \
  audit/computational/src/certify_boundary.cpp \
  audit/computational/src/certify_li2.cpp \
  audit/computational/src/certify_li2_mpfr.cpp \
  -L"$FLINT_PREFIX/lib" -L"$MPFR_PREFIX/lib" -L"$GMP_PREFIX/lib" \
  -lflint -lmpfr -lgmp -lm -pthread \
  -o .build/computational/certify_boundary
.build/computational/certify_boundary --root .

uv run --no-project python audit/computational/verify/check_coefficient.py
uv run --no-project python audit/computational/verify/check_enumeration.py
uv run --no-project python audit/computational/verify/check_minimality.py
uv run --no-project python audit/computational/verify/check_boundary.py
```

The enumeration uses one primesieve thread. For each block the next
program checks the slope bound and refines any inconclusive ranges.
The last step tests both primes of each pair by trial division, checks
for intervening pairs and bounds the two discrepancies.

The four Python commands can also be run on their own. They use exact
rational and integer arithmetic and bounded trial division to check the
saved tables without repeating the enumeration. The numerical result
relies on the programs, libraries, compiler and runtime. The Lean proof
checks its own finite calculations.
