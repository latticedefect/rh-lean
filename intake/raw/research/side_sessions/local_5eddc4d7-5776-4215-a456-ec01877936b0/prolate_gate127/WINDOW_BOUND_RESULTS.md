# Finite-level window bound, measured (2026-10-20)

Script: `window_bound.sage p NCPU` (Sage `@parallel`). Every x-point is streamed to
`window_bound_<p>.log` and appended to `window_bound_<p>.csv`; there is a JSON summary per
discriminant. Levels p = 1013, 5003, 20021, 50021 ran concurrently, in about 80 s in total.

* **CM cells** come from optimal embeddings of ℤ[cω]. At p = 167 they match the earlier j-matching:
  {7, 8, 14} for D = −108 and {3, 10, 10} for D = −243.
* **The coefficient window** S(n) = 6a_η(n) holds exactly below n = 11, 47, 187, 469 (D = −108) and
  7, 22, 83, 206 (D = −243), against p/|D| = 9.4, 46.3, 185.4, 463.2 and 4.2, 20.6, 82.4, 205.8.
* **The tower signal** is Σ_n μ_k(n) K(x/n), with K(y) = y^{5/6} e^{−(log y)²/4}/(2√π). This is
  OpenAI's signal with c = 0 and the level's own 1/𝒮.

| p | D | window N | max R on [N/2, N] | max \|R_tower − R_limit\| in window | R at x ≈ N | slope of log R vs log x |
|---|---|---|---|---|---|---|
| 1013 | −108 | 9 | 0.394 | 3.8e−3 | 0.355 | −0.09 |
| 5003 | −108 | 46 | 0.263 | 9.6e−5 | 0.201 | −0.37 |
| 20021 | −108 | 185 | 0.147 | 2.9e−5 | 0.107 | −0.46 |
| 50021 | −108 | 463 | 0.096 | 1.0e−5 | 0.068 | −0.49 |
| 1013 | −243 | 4 | 0.294 | 1.6e−2 | 0.279 | +0.02 |
| 5003 | −243 | 20 | 0.196 | 7.2e−3 | 0.157 | −0.32 |
| 20021 | −243 | 82 | 0.120 | 1.4e−4 | 0.082 | −0.51 |
| 50021 | −243 | 205 | 0.073 | 4.3e−5 | 0.054 | −0.49 |

R(x) = |signal(x)|/√x.

## Reading
* **The tower converges to OpenAI's signal on its window.** The gap shrinks to about 10⁻⁵.
* **The window bound holds at every level with one constant, B ≈ 0.40**, reached at small x.
* **But this measurement cannot see the zeros.** R falls like x^{−1/2} (slope → −0.49), so the signal is
  essentially constant. It is the x⁰ residue at the trivial zero s = 0 of L(η, s), where 1/L has a pole.
  A zero ρ = β + iγ contributes x^ρ·e^{(ρ−5/6)²}, about x^β·e^{−γ²}, which OpenAI's Gaussian suppresses.
  It would show only at x ≳ e^{2γ²}, astronomically far past every window. So a uniform B at accessible
  levels is consistent with RH, but would also hold with an off-line zero of moderate height.
* **For the finite-level lemma:** the window bound has no numerical content at accessible levels. Its
  content is asymptotic, and a proof has to come from structure: positivity and Deligne at each level,
  CM lifting on the window.
