# tensor_watch — results (2026-12-14)

VERDICT: POSITIVE

All five parts came out as the proposal said. No refutation, and no stop: the product formula held on every matrix and every
Dwork valuation met its bound. One limit applies throughout. The tensor side's `m` tags at every band prime are OpenAI's
theorem (`arithmeticBound`, kernel-checked in the port). This run computes the two sides of that inequality at real primes;
it does not compute their prices on their tensor, which no one can at this size (`SPEC.md` §1).

## A. LevelZ: where the linear loss sits

| kind | x | E/m | E/(m x) | (E/m)/√x | share of the rounding part at q ≤ x/4 | at x/4 < q ≤ x | at q > x |
|---|---|---|---|---|---|---|---|
| flat | 50 | 5.679 | 0.11358 | 0.803 | 0.069 | 0.931 | 0 |
| flat | 1000 | 79.052 | 0.07905 | 2.500 | 0.066 | 0.934 | 0 |
| flat | 20000 | 1546.151 | 0.07731 | 10.933 | 0.067 | 0.933 | 0 |
| sin | 405.3 | 5.318 | 0.01312 | 0.264 | 0.004 | 0.713 | 0.283 |
| sin | 1621.1 | 15.759 | 0.00972 | 0.391 | 0.003 | 0.752 | 0.245 |
| sin | 3242.3 | 29.680 | 0.00915 | 0.521 | 0.003 | 0.680 | 0.317 |

`E = m·Gz(x) + Σ_q Λ(q)(D_q − m(x/q − 1)⁺)`, checked at every row. `Gz(x)` stays between 1.4 and 2.3. The rest of `E`, the
rounding part, is linear in `x` per copy, and 93 % (flat) to 99.7 % (sin) of it comes from moduli `q > x/4`. The flat
coefficient settles at `0.0773`, which is `γ − ½`. The sin coefficient is still falling at `x = 3242`
(`0.0131 → 0.0092`). Measured against the RH scale, `(E/m)/√x` grows like `√x`.

## B. The same Vandermonde as their two-leg tensor

`U_N = (y^j)`, legs one unit apart. Over ℤ its elementary divisors are `0!, …, (N−1)!`: proved by the basis change, and
checked in Sage for `N ≤ 25`. The block formula for `B_p` agreed with Sage's Smith form at `N = 10, 17, 24`.

| N | H = log N | PF total Σ_p (H − B_p) | real size log‖U‖₂ | integer count log V_N | total / integer count |
|---|---|---|---|---|---|
| 50 | 3.912 | 16.04 | 190.77 | 3060.5 | 5.2e−3 |
| 1000 | 6.908 | 201.99 | 6899.92 | 2.705e6 | 7.5e−5 |
| 20000 | 9.904 | 2593.74 | 198058.92 | 1.681e9 | 1.5e−6 |

The product formula holds at every `N`, and every drop lies in `[0, H]`. Its total is of order `N/log N`
(`1.28·N/log N` at `N = 20000`), and the real size is of order `N log N`. At `p = 2` the tensor's drop is `8.68` where the
integer's is `1.4e8`. At the largest prime below `N` it is about 0.

The paper's `[[1,1],[1,1+p]]` has entries with gcd 1, yet a drop of `log 2 − log(1 + 1/p)`. This is the congruence between
full-rank rows that integer divisibility cannot see.

Read: pricing the same Vandermonde as one tensor, with no powers, gives a count about a millionth of the integer's. The
gain does not come from calling the integer a tensor. As the paper says (l. 2399–2401), the improvement "will come from
comparing the values of `P` on different powers of a signal".

## C. One prime at a time in the band `p ∈ (x, 3x]`

| x | ideal Σ log p/p | tag S = Σ d_p log p | integer Σ μ_p log p | integer loss | tag loss | p·μ_p at p ≈ x, 2x, 3x |
|---|---|---|---|---|---|---|
| 50 | 0.99872 | 0.98666 | 0.46398 | 0.53474 | 0.01206 | 0.669, 0.446, 0.026 |
| 1000 | 1.08633 | 1.08567 | 0.49480 | 0.59153 | 0.00066 | 0.667, 0.444, 0.001 |
| 20000 | 1.09821 | 1.09818 | 0.49933 | 0.59888 | 0.00003 | 0.667, 0.444, 0.000 |

The integer here is a Vandermonde on `0..3x`. At band primes `p² > 3x`, so its column bound is its exact valuation. Per unit
degree its band count tends to ½ (the integral gives exactly ½), so it loses `log 3 − ½ = 0.599` of the band's `log 3`.
That loss does not shrink as `x` grows. The reason is that `⌊j/p⌋ = 0` for every column `j < p`: at the bottom of the band
the integer sees `2/3` of each prime's `1/p`, `4/9` in the middle, and nothing at the top.

The tag at the same primes loses `Σ log p/p² ≈ (2/3)/x`.

Dwork's coefficients `λ_k = π^k c_k`, `π^{p−1} = −p`, checked exactly:
- `v(λ_k) ≥ k(p−1)/p²` for `p ≤ 13`, `k ≤ 6p`. Equality holds only at `k = 0`.
- The `c_k` formula agrees with the valuation computed in `ℚ(π)` for `p = 3, 5`, `k ≤ 4p`.
- For `k < p`, `v(λ_k) = k/(p−1)`, where the integer column has `⌊k/p⌋ = 0`.
- At band primes 53, 503 and 5003, `v − k d_p` is `+0.037`, `+0.004` and `+0.0004` at `k = p − 1`.

## D. The gain

Labels `(u, Y₁, B)`, output `y = u + q^m Y₁`, two legs one unit apart, so `H = J = log #values` (every price). The rank
gain from copying `y`, `log rank(u, c, y) − log rank(u, c)`, is exactly `A log q` when `c = Y₁ − B` or `c = Y₁ − B^m`
(Frobenius at `q`), and exactly 0 when `c = Y₁`. This held at all 36 configurations (`q = 2, 3`; `m = 1, q`; `A = 1, 2, 3`;
up to 19 683 labels).

The interpolation matrix of the exact outputs has rank `q^{m+A}` over ℚ, `q^m` after reducing `y` mod `q^m`, and `q` over
`𝔽_q`. The ℚ gain is `A log q`. Reducing before interpolating collapses it, which is the paper's warning (l. 1220–1223).

Shared-label checks:
- A final copy at `D/100` on the segment `[O, D]` has `W = 1`, so `e(T) = 0`. This is the paper's trivial example.
- A copy at the triangle's third vertex has `W = 3/2`.
- Their construction's constant is `Δ log q/100 = 3.0e−4` at `q = 3` and `3.7e−3` at `q = 10⁶`.

## E. Loss against count, three ways

Setup: `q = 3`, band `(X, 3X]`, `m` the largest power of 3 with `m² ≤ X` (the paper's `m ≍ X^{1/2−δ}` at `δ → 0`; the Lean's
`X = m² b^100` takes `m` far smaller), `A = ⌊√log m⌋`.
- Tensor ledger per output: count `m S` against height `(m + A) log 3`. The `C√log m` of `Admissible.height` is left out,
  since `C` is not fixed.
- Integer in the band, per unit degree: count `Σ μ_p log p` against `log 3X`.
- Tom's door: `(E/m)/(x log x − (1 + γ)x)`, flat Vandermonde, from part A.

| X | m | A | m(S − log 3) | tensor loss | tensor loss/count | integer loss/count (band) | Tom's door loss/count |
|---|---|---|---|---|---|---|---|
| 50 | 3 | 1 | −0.336 | 1.434 | 4.85e−1 | 9.80 | 4.87e−2 |
| 1000 | 27 | 1 | −0.349 | 1.448 | 4.94e−2 | 15.18 | 1.48e−2 |
| 20000 | 81 | 2 | −0.035 | 2.233 | 2.51e−2 | 21.03 | 9.28e−3 |
| 10⁵ | 243 | 2 | −0.758 | 2.956 | 1.11e−2 | 24.28 | — |
| 10⁶ | 729 | 2 | −0.043 | 2.240 | 2.80e−3 | 28.83 | — |
| 10⁸ | 6561 | 2 | −0.174 | 2.371 | 3.29e−4 | 38.04 | — |

- **Tensor ledger.** The loss per output stays between 1.3 and 3.0: `A log 3` plus at most `0.80`. Loss/count falls like
  `1/m`, that is like `x^{−1/2}` up to `√log`. This is the RH scale.
- **Integer in the band.** Loss/count grows like `2 log 3X − 1`. At the tensor's height `3^{m+A}` its loss would be linear
  in `m`: last column of the run's table, `(m + A) log 3 − count`.
- **Tom's door.** Loss/count falls like `(γ − ½)/(log x − 1 − γ)`. That formula gives `0.009274` at `x = 20000`, against
  `0.00928` measured.
- **At Tom's windows (`x ≤ 20000`) Tom's door has the smaller ratio.** At `x = 20000` it is `9.3e−3`, against the ledger's
  `2.5e−2`, because the ledger's `A log 3` is a fixed cost and `m ≤ √x` is still small. Extrapolating Tom's ratio from that
  formula (not measured) gives `0.0078` at `10⁵` and `0.0063` at `10⁶`. On that extrapolation the ledger passes it between
  `10⁵` and `10⁶`.
- **The true primes show no excess.** `√X (S − log 3)` lies in `[−1.26, 0.07]`. The contradiction hypothesis would need
  `m(S − log 3) ≥ m^ξ`.

## Reading: where LevelZ's linear loss goes

1. **The loss sits at primes comparable to `x`.** Part A puts 93–99.7 % of it at moduli `q > x/4`. Part C shows the
   mechanism there: the integer's multiplicity at `p` is `⌊j/p⌋`, which is 0 on every column below `p`. In the band the
   integer keeps ½ of `log 3` and loses a constant `0.599` per unit degree.
2. **OpenAI counts only those primes**, the band `(X/s)E` with `p ≥ X/m^{5ξ}`. There each power carries Dwork's valuation
   `k(p−1)/p²`, which is fractional and linear in `k`, with no floor. The band loss falls to `(2/3)/x`. A fractional
   valuation `k/(p−1)` counts only through a real-valued price over `ℚ(π)`, read through powers. Part B shows that one
   tensor without powers counts almost nothing.
3. **Multiplicity `m` per output comes from `m` factors.** It needs Frobenius at the digit prime `q`
   (`b^m ≡ b mod q`) plus the plane geometry that forces each factor to supply `1/m` of the momentum. It does not come from
   a column index `j ≈ m p`. The height is then `m log q` plus `A` extra digits. Their rank gain is exactly `A log q` per
   output, and it survives only when the auxiliary residue is `Y₁ − B`, not `Y₁` (part D).
4. **The per-output loss is `O(√log m)` against a count of `m log q`.** The relative loss is at the RH scale `x^{−1/2}`, not
   the integer's `1/log x`.

Not computed:
- `H`, `J` or `P_p` on any tensor with three or more sites that is not a product of shared labels;
- the pressure;
- whether a written-down admissible family passes the tag test at any computable size.

The `m` tags are their kernel-checked theorem, not a number measured here.
