# Reproduce the gap-six result

Run the commands from the directory containing this file. Use `uv` for
Python 3.10 or later and `elan` for Lean and Lake.
The file `lean-toolchain` selects Lean 4.33.1. The package uses mathlib
4.33.1 and the dependency versions in `lake-manifest.json`. There is
no need to run `lake update`.

## Regenerate the Lean inputs

These commands recalculate the inputs and compare them with the
supplied files.

```sh
uv run --no-project python generate/generate_formal_certificate.py --check
uv run --no-project python generate/generate_r1x.py --check
uv run --no-project python generate/generate_r2_closure.py --check
uv run --no-project python generate/generate_c6_certificate.py --check
uv run --no-project python generate/generate_c6_precise.py --check
uv run --no-project python generate/generate_c6_precise.py --numeric-from-manifest --check
uv run --no-project python generate/generate_h_certificate.py --check
uv run --no-project python generate/generate_h_join.py --check
uv run --no-project python generate/check_production.py
```

The last command generates 21 pairs of data and check modules in a
temporary directory. The other commands check the table of base primes,
initial values, coefficient bounds and estimates for the integral.

## Check the proof and the saved results

The first command compares the Lean imports and all 339 uses of
`native_decide` with the saved [axiom report](audit/formal/AxiomAudit.log)
and [list of axioms](audit/formal/TCB_AUDIT.json).

```sh
uv run --no-project python audit/check_tcb.py
uv run --no-project python audit/computational/verify/check_coefficient.py
uv run --no-project python audit/computational/verify/check_enumeration.py
uv run --no-project python audit/computational/verify/check_minimality.py
uv run --no-project python audit/computational/verify/check_boundary.py
```

The other four commands check the saved coefficient bounds, pair counts,
exclusion of earlier crossings and signs at the last two pairs. They use
exact arithmetic and trial division. They neither count the pairs again
nor rebuild the Lean proof.

To repeat the numerical calculation, follow the
[numerical guide](audit/computational/README.md) in a separate copy.

For the full Lean proof, start with an empty build directory. The first
command below removes any previous build of the project.

```sh
rm -rf .lake/build
lake build Gap6
mkdir -p .build
lake env lean lean/Gap6/AxiomAudit.lean | tee .build/AxiomAudit.log
```

`lake build Gap6` builds the full proof and runs all 339 calculations
that use `native_decide`. The last command prints the axioms and saves
the report in `.build/AxiomAudit.log`.

Look for `Gap6.gap6_first_crossing_with_count` and
`Gap6.gap6_first_real_crossing`. Each should list the same 342 axioms.
They are `propext`, `Classical.choice`, `Quot.sound` and 339 named equality
axioms from native evaluation.

The equality axioms require trust in Lean’s compiler and native
evaluator. The report lists them without independently checking
the calculations.

## Repeat the numerical calculation

Use a disposable copy of the package when following the
[numerical guide](audit/computational/README.md). The programs
in `audit/computational/src/` write to `audit/computational/data/`.
Use the versions listed in `audit/computational/TOOL_VERSIONS.json`.

- primesieve 12.15
- FLINT/Arb 3.6.0
- MPFR 4.2.2
- GMP 6.3.0

First calculate bounds for the coefficient with Arb and check them
independently with MPFR. Then count the pairs in 2,601 intervals divided
into 20,804 blocks. The next program rules out earlier crossings by
checking whole blocks, subdividing them where necessary and checking
47 pairs individually. The last program tests all four primes in the
last two pairs, checks that no pair lies between them and bounds both
discrepancies. Finish with the four Python checks in the guide.

## Reproduction dates

The numerical calculation was reproduced on 27 September 2026 and again on
26 December 2026. The full Lean proof was reproduced on 28 September 2026.
