# tensor_physics — results (2026-12-14)

VERDICT: POSITIVE

Both parts came out as the proposal said. No refutation.

## (a) Dwork's root lies in the cyclotomic field at p

For every prime `p ≤ 31`, `u = −p/(ζ − 1)^{p−1}` is a unit at `(1 − ζ)` and satisfies `u ≡ 1` there. So by Hensel,
`π = (ζ − 1)·u^{1/(p−1)}` lies in `ℚ_p(ζ_p)`.

Globally the two fields are the same only at `p = 2` and `p = 3`. From `p = 5` on, `ℚ(π)` has extra ramification at the
primes dividing `p − 1`:

| p | disc ℚ(ζ_p) | disc ℚ(π) |
|---|---|---|
| 5 | 5³ | 2⁸·5³ |
| 13 | 13¹¹ | 2²⁴·3¹²·13¹¹ |
| 31 | −31²⁹ | −3³⁰·5³⁰·31²⁹ |

So OpenAI's tag field agrees with the split torus `𝔽_p^×`, of order `p − 1`, at the place `p`, and only there.

## (b) The band across one boost period

Setup: `S = Σ_{X/s < p ≤ 3X/s} (p−1)/p² · log p`, over 200 dilations `s = 3^{j/200}` (one period of the boost by
`2η = log 3`).

| X | min √(X/s)(S − log 3) | max | mean | max abs | growth per decade |
|---|---|---|---|---|---|
| 10⁴ | −1.2545 | 0.2464 | −0.4950 | 1.2545 | — |
| 10⁵ | −1.2601 | 0.1513 | −0.4896 | 1.2601 | 1.005 |
| 10⁶ | −1.2980 | 0.0882 | −0.4857 | 1.2980 | 1.030 |
| 10⁷ | −1.3638 | 0.2026 | −0.4581 | 1.3638 | 1.051 |

At the true primes, the band carries `log 3 = 2η` at every dilation of the period, to within `1.37/√(X/s)`. The largest
deviation grows by at most 5 % per decade, far below the factor 3 a power excess would need. It also stays far below
`log² X` (85 → 260).

Post hoc, not tested: the steady mean offset of about `−0.46` to `−0.50` is of the size of the prime squares that the
band's prime-only sum leaves out. Those squares contribute `(1 − 1/√3) ≈ 0.42` on the `√X` scale. That share sits at the
same `X^{−1/2}` as the critical line.
