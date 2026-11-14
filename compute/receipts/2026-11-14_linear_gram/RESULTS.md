# linear_gram — results (run and written up 2026-11-14)

VERDICT: NEG for H1 and H2 (no Gross Gram of level vectors linear in the window is within 0.44 of the pole-free Weil form: `η` row against `Q_η` 0.49 to 0.82, trivial row and photon against `Q_Z₀`, `Q_ζ` 0.44 to 1.00, over two exponents, two shifts, the Eichler, Fricke-sector and pencil forms, two spans and three levels; Tom's rule is NEG at `d ≥ 0.1`; for the `η` row `d` rises with the level and the random spectrum does as well from 20021 on); H3 not evaluated (no candidate below 0.3). Post hoc: the photon's Gram at exponent 3/2 is the pole term in the limit (distance 0.39, 0.18, 0.083 at `N = 46, 185, 463`)

Every number is in `data/results_<p>.json` and `tables.md`; the post hoc items are in `data/posthoc.json`.

## Controls
* **C1 (Brandt side): PASS, with my paper formula wrong as written.** `G_11(k) = 6a_η(k)` for `k < N` exactly (max difference
  `≤ 9·10⁻¹⁶`) and `G_12(k) = 0` for `k ≤ N` at all three levels; the Fricke dual starts at 47, 186, 464. `|phase| = 1`
  (`1, ω, ω`). The Hecke relation against vectors built from the full theta columns (5003, `m, n ≤ 60`, all nine row pairs):
  `1.1·10⁻¹³`. The paper identity `Σ_{d|(m,n)} d·a_η(mn/d²) = Σ_{j|(m,n)} e(j) a_η(m/j) a_η(n/j)`: with the primitive `χ₋₃` in
  `e`, as the proposal wrote it, it fails at 5 of 182, 22 of 993, 54 of 2915 pairs `mn < N` (first at `m = n = 2`: 2 against 3);
  with the character taken mod 108 (zero at 2 and 3, the weight-1 form's own) it holds at every pair at every level. `e(j) ≥ 1`
  in both readings. So inside the level's window the Gram is `6 Σ_j e(j) Φ_j ⊗ Φ_j` with `e(2^i) = 2^i`, `e(3^i) = 3^i`,
  `e(q^i) = q^i − χ₋₃(q) q^{i−1}` otherwise; the proposal's formula had the character wrong at 2.
* **C2 (targets): PASS.** Cosine span, `N = 46 / 185`: `Q_η` `(16,0,0)` / `(15,1,0)` (the smallest eigenvalue at 185 is
  `+5.8·10⁻¹⁰`, under the tolerance `10⁻⁹·max|λ|`); `Q_Z₀` `(15,0,1)` both; `Q_ζ` one negative square (`−9.85`, `−17.5`) and 7
  and 9 eigenvalues at the float floor (`|λ| ≤ 1.4·10⁻¹³`). Sine span, lowest eigenvalue of `Q_η`: `0.08472`, `7.171·10⁻⁷`
  (registered `0.0847`, `7.17·10⁻⁷`).
* **C3 (basis): PASS.** Over 20 random changes of basis the linear candidate's `d` moves by at most `5·10⁻¹⁶`. The 2026-10-24
  quadratic recipe moves: cosine 5003 `0.921 … 0.947` (stored basis `0.940`), sine 5003 `0.839 … 0.926` (`0.867`), cosine 20021
  `0.854 … 0.924` (`0.895`), sine 20021 `0.765 … 0.912` (`0.745`).
* **C4 (old numbers): PASS.** The quadratic recipe (`P_η`, `Pen₂`, cosine, against `Q_η`): `0.9401`, `0.8950` (registered
  `0.940`, `0.895`). F4 of `fricke_parity_v2` from these rows: `0.6701` at `s = 0.5170` (stored `0.6701`, `0.5170`), `0.7130` at
  `s = 0.7096` (stored `0.7130`, `0.7096`).
* **C5:** the null (200 random spectra) and the wrong-level control were computed as registered, with the differences in `RUN.md`.

## H1: the `η` row against `Q_η`. NEG
`d` after the best scalar; in brackets the share of the 200 null draws at or below the candidate (0.00 = below every draw).

| candidate | 5003 cos | 5003 sin | 20021 cos | 20021 sin | 50021 cos | 50021 sin |
|---|---|---|---|---|---|---|
| `𝒢`, σ = 1/2, a = 0 | 0.527 (0.00) | 0.537 (0.01) | 0.654 (0.01) | 0.672 (0.08) | 0.736 (0.10) | 0.749 (0.15) |
| `𝒢`, σ = 1/2, a = a* | 0.535 (0.01) | 0.524 (0.01) | 0.675 (0.09) | 0.676 (0.07) | – | – |
| `𝒢`, σ = 1, a = 0 | 0.662 (0.17) | 0.673 (0.57) | 0.712 (0.46) | 0.650 (0.49) | 0.739 (0.38) | 0.676 (0.47) |
| `𝒢`, σ = 1, a = a* | 0.707 (0.43) | 0.615 (0.24) | 0.727 (0.51) | 0.649 (0.54) | – | – |
| `𝒢⁺`, σ = 1/2, a = 0 | 0.568 (0.01) | 0.493 (0.00) | 0.719 (0.25) | 0.711 (0.17) | 0.817 (0.68) | 0.815 (0.62) |
| `𝒢⁺`, σ = 1/2, a = a* | 0.631 (0.17) | 0.558 (0.01) | 0.762 (0.64) | 0.770 (0.70) | – | – |
| `𝒢⁺`, σ = 1, a = 0 | 0.721 (0.49) | 0.659 (0.10) | 0.771 (0.67) | 0.639 (0.09) | 0.814 (0.69) | 0.676 (0.16) |
| `𝒢⁺`, σ = 1, a = a* | 0.771 (0.73) | 0.577 (0.01) | 0.806 (0.81) | 0.655 (0.24) | – | – |
| `𝒢⁻`, σ = 1/2, a = 0 | 0.609 (0.10) | 0.656 (0.48) | 0.707 (0.10) | 0.759 (0.66) | 0.793 (0.46) | 0.813 (0.61) |
| `𝒢⁻`, σ = 1/2, a = a* | 0.589 (0.03) | 0.631 (0.29) | 0.746 (0.47) | 0.744 (0.46) | – | – |
| `𝒢⁻`, σ = 1, a = 0 | 0.656 (0.02) | 0.720 (0.70) | 0.695 (0.12) | 0.725 (0.76) | 0.731 (0.12) | 0.751 (0.70) |
| `𝒢⁻`, σ = 1, a = a* | 0.687 (0.09) | 0.703 (0.65) | 0.715 (0.17) | 0.739 (0.81) | – | – |
| `𝒫₂`, σ = 1/2, a = 0 | 0.568 (0.35) | 0.567 (0.15) | 0.656 (0.04) | 0.680 (0.21) | – | – |
| `𝒫₂`, σ = 1/2, a = a* | 0.531 (0.03) | 0.553 (0.12) | 0.675 (0.23) | 0.685 (0.28) | – | – |
| `𝒫₂`, σ = 1, a = 0 | 0.680 (0.80) | 0.704 (0.93) | 0.708 (0.88) | 0.686 (0.95) | – | – |
| `𝒫₂`, σ = 1, a = a* | 0.691 (0.83) | 0.654 (0.91) | 0.709 (0.84) | 0.680 (0.92) | – | – |

Every candidate has `d ≥ 0.1` at both levels on both spans: the refutation holds. The smallest `d` is `0.493` (`𝒢⁺`, σ = 1/2,
a = 0, sine span, 5003). Reported:
* **`d` rises with the level.** `𝒢` (σ = 1/2, a = 0): `0.527 / 0.537`, `0.654 / 0.672`, `0.736 / 0.749` at 5003, 20021, 50021.
* **The null.** At 5003, 2 of the 32 (candidate, span) pairs are below every null draw (`𝒢` σ = 1/2 a = 0 on the cosine span,
  `0.5265` against a null minimum `0.5267`; `𝒢⁺` σ = 1/2 a = 0 on the sine span, `0.493` against `0.568`) and 11 are at or
  below the 5th percentile. At 20021: none and 2 of 32. At 50021: none of 12. Median share `0.17`, `0.46`, `0.47`.
* **It is closer to the archimedean term than to the form, and it does not see the comb.** `𝒢` (σ = 1/2, a = 0) against
  `Arch₁₀₈`: `0.482 / 0.494`, `0.577 / 0.566`, `0.648 / 0.645`; against `−Comb_η`: `0.987 … 1.000` for every candidate.
* **All of it is the part inside the level's window.** The part with `mn/d² < N`: `0.501 / 0.532`, `0.661 / 0.666`,
  `0.733 / 0.747`; the part outside: `0.96 … 1.00`. The pairs across the edge, where the level's own coefficients and the
  Fricke dual enter, are orthogonal to the form.
* **The level does not matter.** From another level's rows on the same window `𝒢` (σ = 1/2, a = 0) changes by at most `0.03` (`0.527` own
  against `0.502`, `0.509`; `0.654` against `0.665`; `0.736` against `0.742`). The sector Grams move either way (5003 sine:
  `𝒢⁺` own `0.493`, other `0.624`, `0.599`; `𝒢⁻` own `0.656`, other `0.465`, `0.504`).
* Every `P_η` candidate is positive definite on the span. The best nonnegative combination of `𝒢⁺` and `𝒢⁻`: `0.487 … 0.749`,
  never more than `0.02` below the best of `𝒢`, `𝒢⁺`, `𝒢⁻`.

## H2: the trivial row and the photon against `Q_Z₀` and `Q_ζ`. NEG
All 32 (candidate, target) pairs have `d ≥ 0.44`. The smallest: `P₀~`, `𝒢`, σ = 1, a = 0 against `Q_ζ`: `0.504` (20021
cosine), `0.494`, `0.443` (50021); the photon alone gives `0.528`, `0.537`, `0.464` there. These fits use a negative scalar
(`c = −0.06`, `−0.04`): a positive Gram times a negative number against the form's one negative square. The pencil form of
`P₀~` has exactly one negative square on the cosine span in all eight cases, with mirror cosine `0.78 … 0.92` (`≥ 0.9` only at
σ = 1, a = a*: `0.915`, `0.917`), and `d ≥ 0.63`; the photon's pencil form is `(0, 15, 1)` with mirror cosine `0.84 … 0.96`.
Full table: `tables.md`.

## H3
Not evaluated: no candidate has `d < 0.3`.

## Registered predictions, scored
* Tom's rule (NEG at `d ≥ 0.1` for every variant): NEG.
* Mine (negative on H1 and H2, every `d ≥ 0.3`, the null overlapping): held (minimum `0.443`); the null overlaps from 20021 on
  and, at 5003, leaves 2 of 32 pairs below every draw.
* The paper identity: my formula had the wrong character at 2; with the form's own character it holds exactly (C1).

## After the run (post hoc, not registered; `lg_posthoc.py`, `data/posthoc.json`)
1. **The photon's Gram at exponent 3/2 is the pole term.** `Φ_s(g) = Σ_{1<n<N} g(log n − L/2) σ(n) n^{−s}` on the cosine span
   against the pole's functional `M₀(g) = ∫ g e^{−w/2}` (cosine in the `L²` dual metric, `N = 46, 185, 463`):

   | `s` | 1/2 | 1 | 3/2 | 2 |
   |---|---|---|---|---|
   | cosine with `M₀` | 0.884, 0.845, 0.835 | 0.962, 0.942, 0.932 | 0.959, 0.9914, 0.9983 | 0.823, 0.865, 0.879 |

   At `s = 3/2` the distance of `Φ Φᵀ` to the pole term is `0.391`, `0.184`, `0.083`, and the best multiple of `M₀` is `3.96`,
   `5.85`, `7.44` against `ζ(2) N^{1/4} = 4.28`, `6.07`, `7.63`. On paper: `σ(n)` has mean value `ζ(2) n`, so
   `Φ_s(g) ≈ ζ(2) N^{(2−s)/2} ∫ g(w) e^{(2−s)w} dw`, which for even `g` is the pole's functional exactly at `s = 3/2`. So the
   photon line of the level, with the window laid across `1 < n < N` and weight `n^{−3/2}`, carries the pole of the Weil form,
   with the sign of the metric: positive in the Eichler metric, negative in the pencil. The registered exponents were 1/2 and 1.
2. **At exponent 3/2 nothing else improves.** The `η` row against `Q_η`: `0.85 … 0.94` (null shares `0.12 … 0.99`); `P₀~`
   against `Q_Z₀`, `Q_ζ`: `0.88 … 1.00`; the pencil form of `P₀~` keeps one negative square, mirror cosine `0.75 … 0.81`.

## Not established
Any map other than this one (the window sampled at the integers of one interval, Hecke translates of the CM vector, two
registered exponents, two shifts); the pencil forms at 50021; levels above 50021; the targets beyond float64 (`ζ`'s form has 7
to 10 eigenvalues at the float floor on these spans, so `d` against `Q_ζ` is decided by its negative square and its few large
eigenvalues); the paper identity as a Lean statement; why two pairs at 5003 sit below the null. Added the same day: the photon
limit of item 1 is proved in Lean for a fixed window (`intake/raw/plans_2026-11-14/photon_pole/PhotonPole.lean`,
`RH.PhotonPole.tendsto_photonFunctional`); the run's widening windows are not covered by it.
