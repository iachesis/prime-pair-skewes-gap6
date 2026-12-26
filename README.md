# Prime pairs at gap six

At **349,018,493,647**, the count of prime pairs at distance six first
exceeds the Hardy–Littlewood estimate. The pair
**(349,018,493,647, 349,018,493,653)** brings the count to **1,416,008,996**.
The previous pair is (349,018,493,563, 349,018,493,569).

## What counts as a crossing?

We count a pair `(p, p + 6)` as soon as the cutoff `x` reaches the
smaller prime `p`. Other primes may lie between the two members.
Write `π₆(x)` for the count and `D₆(x)` for the discrepancy.

```text
C₆ = 4 ∏(1 - 1/(q - 1)²),  over primes q > 2,
Li₂(x) = ∫₂ˣ dt/(log t)²,
D₆(x) = π₆(x) - C₆ Li₂(x).
```

The discrepancy is the count minus the estimate.
We seek the first cutoff at which this difference is strictly positive.
Between pairs the count stays fixed while the estimate grows, so a first
crossing can occur only when a pair enters the count. The proof uses
the estimate without assuming the Hardy–Littlewood conjecture.

## The result in Lean

```lean
Gap6.gap6_all_prior_pair_discrepancies_neg :
  ∀ q < 349018493647, Pair 6 q → D 6 q < 0

Gap6.gap6_first_crossing_with_count :
  FirstCrossingWithCount 6 349018493647 1416008996

Gap6.gap6_first_real_crossing :
  IsFirstRealCrossing 6 349018493647
```

The first theorem gives a strictly negative discrepancy at every earlier
pair. The second proves that both members of the crossing pair are prime,
gives the count and shows that this is the first pair with a positive
discrepancy. The third covers every real cutoff from 2 to the crossing.

## How the proof works

The [Lean proof](lean/Gap6.lean) counts the pairs in blocks. A lower
bound on how fast the estimate grows lets one integer comparison rule
out a crossing at every pair in a block. Smaller blocks and direct
calculations settle the remaining cases.

## What the proof relies on

Both final theorems use `propext`, `Classical.choice` and `Quot.sound`.
They also depend on 339 calculations made with `native_decide`.
Each adds a named equality axiom, so the proof relies on Lean’s
compiler and native evaluator.
The [list of axioms](audit/formal/TCB_AUDIT.json) gives the
339 names shared by both theorems.

Passing to real cutoffs requires no further native evaluation.

## Independent numerical calculation

A separate [calculation](audit/computational/README.md) uses primesieve
to count pairs and interval arithmetic to bound the discrepancy.
Its tables supply starting values for the proof. Lean checks these
values against its own definitions.

## How to reproduce the result

See [REPRODUCE.md](REPRODUCE.md) for instructions.
The numerical calculation was reproduced on 27 September 2026 and again on
26 December 2026. The full Lean proof was reproduced on 28 September 2026.

## Author, citation and licences

Oleksandr Ozeran
([ORCID 0009-0007-6054-4228](https://orcid.org/0009-0007-6054-4228)).
See [CITATION.cff](CITATION.cff) for citation details.

The paper on gap six has DOI
[10.5281/zenodo.25645790](https://doi.org/10.5281/zenodo.25645790).
The companion paper on gap eight has DOI
[10.5281/zenodo.25645765](https://doi.org/10.5281/zenodo.25645765).

The original code is licensed under [BSD 3-Clause](LICENSE).
The data and scientific documentation are licensed under
[CC BY 4.0](LICENSE-DATA). Lean and mathlib have their own licences.

The Euler product argument in [C6Euler.lean](lean/Gap6/C6Euler.lean)
adapts three lemmas and a proof from
[PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Arithmetic/EulerProducts.lean).
Copyright (c) 2026 Axiom Math. All rights reserved.
Axiom Math wrote the original argument and licensed it under
[Apache 2.0](LICENSE-PrimeGapsLib).

## Earlier manuscript

Oleksandr Ozeran obtained the values for gaps six and eight independently.
He submitted
[*Skewes Numbers for Prime Pairs at Gaps Six and Eight*](arxiv-submit-7876258-2026-07-29.pdf)
to arXiv as `submit/7876258`. The original text reflects the literature as
the author knew it in July.

> Submitted to arXiv on 29 July 2026, declined on 30 July 2026, not posted
