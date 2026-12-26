# Mathematical basis of the computational certificate

This note states the analytic and integer inequalities used by the finite
certificate. It records mathematical arguments separately from the
computed values and software trust boundary. The finite first-crossing claim
does not assume the Hardy–Littlewood conjecture.

## Definitions and normalization

For an integer `p`, let `Pair_6(p)` mean that both `p` and `p + 6` are prime;
consecutiveness is not required. For real `x >= 2`,

```text
pi_6(x) = #{p in N : p <= x and Pair_6(p)}.
```

The cutoff is inclusive on the lower member. Define

```text
Ctp = product over primes q > 2 of (1 - 1/(q - 1)^2),
C6  = 4 Ctp,
Li2(x) = integral from 2 to x of dt/(log t)^2,
H(x) = C6 Li2(x),
D6(x) = pi_6(x) - H(x).
```

For the pattern `{0,6}`, the local factor at `q=2` is `2`. At `q=3` the two
offsets occupy one residue class, giving local factor `3/2`; the generic odd
prime factor at `3` in `Ctp` is `3/4`. That correction ratio is `2`, so the
fixed gap-six coefficient is `C6 = 4 Ctp`. This is the benchmark normalization
used by the certificate, not an assertion of the Hardy–Littlewood
conjecture.

## Positivity, convergence, and the zeta–Möbius identity

Each Euler-product factor is positive. For a prime `p > 2`,

```text
1 - 1/(p - 1)^2 = (1 - 2/p)/(1 - 1/p)^2,
log(1 - 1/(p - 1)^2)
  = -sum_{k >= 2} (2^k - 2)/(k p^k).
```

The positive double series after removing the leading minus sign converges
absolutely: it is bounded by
`sum_{n >= 3} sum_{k >= 2} 2^k/(k n^k)`, which converges (the inner sum is
`O(n^-2)`). Thus the sum of the logarithms converges to a finite real number,
and the product has a strictly positive limit. Summing the expansion gives,
with the prime 2 removed from the prime sum,

```text
log Ctp = -sum_{k >= 2} ((2^k - 2)/k) (P(k) - 2^-k),
P(s) = sum over primes p of p^-s.
```

For `s > 1`, expanding the absolutely convergent Euler product gives

```text
log zeta(s) = sum_{r >= 1} P(rs)/r.
```

Möbius inversion then yields

```text
P(s) = sum_{m >= 1} (mu(m)/m) log zeta(ms).
```

The sum exchange in this inversion is justified by absolute convergence: the
weighted double sum is bounded by
`sum_p p^-s/(1 - p^-s)^2`, which is finite for `s > 1`. These identities
reduce the coefficient to rigorously enclosed finite zeta sums plus explicit
tails; the implementation is not the proof of the identities.

For the outer sum truncated after `K`, the omitted positive magnitude in the
sum preceding the leading minus sign is bounded by

```text
R_outer(K) = (3/(K+1)) (1 + 3/K) (2/3)^(K+1).
```

Indeed, for `k >= 2`,
`0 < P(k) - 2^-k <= 3^-k (1 + 3/(k-1))`; summing the resulting geometric
majorant gives the displayed bound. For the Möbius sum, use
`0 < log zeta(t) <= zeta(t)-1 <= 2^-t (1 + 2/(t-1))` for `t > 1`. With
`M_k = max(1, floor(T/k))`, the omitted tail for each `P(k)` is bounded by

```text
R_P,k = 1/(M_k+1)
        * (1 + 2/(k(M_k+1)-1))
        * 2^(-k(M_k+1))/(1 - 2^-k).
```

The aggregate contribution is
`sum_(k=2)^K ((2^k-2)/k) R_P,k`. The certificate uses exact/outward arithmetic
for these bounds. Its finite-enclosure parameters and resulting
intervals are recorded in the adjacent C6 certificate and cross-check files.

## The `Li2` identity and event-point sufficiency

For `x > 1`, differentiating

```text
F(x) = Ei(log x) - x/log x
```
gives `F'(x) = 1/(log x)^2`. Therefore, by the fundamental theorem of
calculus,

```text
Li2(x) = Ei(log x) - x/log x - (Ei(log 2) - 2/log 2).
```

Since `C6 > 0`,

```text
H'(x) = C6/(log x)^2 > 0,
H''(x) = -2 C6/(x (log x)^3) < 0  (x > 1).
```
So `H` increases and `H'` decreases. Between pair lower members, `pi_6` is
constant and `D6` decreases. At each pair lower member, `pi_6` jumps up by
one. Consequently, if all pair events before a candidate have nonpositive
discrepancy and the candidate event has positive discrepancy, positivity
cannot first occur at any intervening real cutoff. The finite event checks
therefore establish the corresponding real-cutoff first-crossing statement.

## Block exclusion and exact integer envelope

Let `a,b` be integers with `2 <= a < b`, and let `N` count pair lower members
strictly below `a`. An empty block needs no test. Otherwise, write the events
in `[a,b)` as `a <= p_1 < ... < p_k < b`, indexed from `j=1`. Then
`pi_6(p_j)=N+j`. If `m_b` is a certified lower bound with
`0 < m_b <= H'(b)`, monotonicity of `H'` implies

```text
H(p_j) - H(a) = integral_a^p_j H'(t) dt >= m_b (p_j-a).
```
For any certified lower bound `H_L(a) <= H(a)`, it follows that

```text
D6(p_j) <= N - H_L(a) + j - m_b (p_j-a).
```

The certificate uses `Q=2^64`, an integer `M` such that `M/Q <= H'(b)`, and
an integer `L` such that `L/Q <= H_L(a) <= H(a)`. Set

```text
E_j = Q*j - M*(p_j-a),
E_max = max_j E_j.
```
Then every event in the block satisfies

```text
Q * D6(p_j) <= Q*N - L + E_max.
```
Thus the exact integer condition `Q*N - L + E_max < 0` certifies strict
negativity at every event in that block. A block with equality is treated as
unresolved and must be refined or directly checked;
it is not counted as a strict exclusion.

## What the certificate computes and trusts

The inequalities above reduce the sign question to finite comparisons.
The programs compute the counts, block endpoints, maxima and dyadic
enclosures. They also test the four boundary primes by trial division
through the square root and check that the two pairs are consecutive in
the list of pairs. The calculation relies on primesieve, FLINT/Arb,
MPFR/GMP, the compiler, the runtime and the programs that perform and
check the arithmetic. The [Lean proof](../README.md) has its own
assumptions.
