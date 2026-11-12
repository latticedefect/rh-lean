# born_exact — proposal (registered 2026-11-12, before any computation)

Tom: "Register the run" (after "you should fix it"). `intake/raw/plans_2026-11-12/born_photon/` (`RH.BornPhoton`, standard
axioms) fixed the thesis's Born witness: the photon's Satake parameter `(q + 1)/(2√q) = cosh(½ log q)` was clamped by
`arccos` to angle 0, which is the whole `2ĝ(0)²` floor of `plans_2026-11-11/born_floor/`; at its exact (imaginary) angle
the photon's term is `2M₀²`, the Weil form's pole term, `0` on pole-free windows (`bornWitnessExact_photon`). This run
measures the fixed witness against the Weil form. It proves nothing.

## Disclosure
Seen before: the thesis's runs 307, 307b, 376, 377 (`intake/raw/thesis_rh/sage/`) on the old witness (photon at angle 0):
`bornWitness/weilForm` 10²–10⁶, `bornWitness/dim` level-independent (Sato–Tate); 307b part (b) noted the clamp. Nothing of
the fixed witness has been computed.

## QUESTION
With every Hecke-2 eigenvalue at its exact Satake angle, does the Born witness of Brandt levels approach the Weil form on
pole-free windows, as the thesis's `scaffold_born_tower_transfer` asks?

## Objects (fixed before the run)
* Windows: the thesis's bump `h_x(w) = exp(1 − 1/(1 − (w/L)²))` on `|w| < L = log x/2`, `x ∈ {2, 3, 5, 11}`, and its
  pole-free image `g_x = h_x/4 − h_x''` (the sealed `exists_Qpre` / `cosTransform_Q` form: `ĝ = (τ² + ¼) ĥ`, `M₀(g_x) = 0`),
  supported in `[−L, L]`.
* `W(x) = weilForm x g_x = (1/π) ∫₀^∞ ĝ² k − 2 Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n)` (pole term `0`).
* Levels: the primes `p ∈ {101, 167, 263, 389, 503, 701, 1009, 1511, 2003, 3001}`; the Hecke-2 eigenvalues `t_i` of Sage's
  `BrandtModule(p).hecke_matrix(2)` (exact integer matrix; eigenvalues in float64); scale `q = 2`.
* `B_old(p, g)` = the thesis's witness `2 Σ_i ĝ(arccos(clamp(t_i/(2√2))))²` (photon at angle 0, angles unscaled).
* `B_exact(p, g)` = `RH.BornPhoton.bornWitnessExact`: `2 Σ_i termExact(2, t_i, g)`; cusp eigenvalues at frequency
  `arccos(t/(2√2))/log 2`, the photon `t = 3` at frequency `i/2` with term `M₀(g)² = 0`.
* `B_per(p, g)` = the periodised witness: `Σ_{cusp f} Σ_{γ ∈ (±θ_f + 2πℤ)/log 2} ĝ(γ)²` (all `γ` with `2^{iγ} = e^{±iθ_f}`,
  both signs, so twice the sum over `γ > 0`), plus the photon's `2M₀² = 0`.

## Method
numpy float64 with Gauss–Legendre quadrature: `ĥ(τ)` on `[−L, L]` (600 nodes), `g = h/4 − h''` from the analytic
derivatives of the bump; `ĝ(τ) = (τ² + ¼) ĥ(τ)`; the `τ`-integral of `W` on `[0, T]` in panels, `T = 3000` and `6000`;
`k(τ) = Re ψ(¼ + iτ/2) − log π` by `scipy.special.psi`; `A_g` spectrally. `B_per` summed over `|γ| ≤ T`. Levels in
parallel (`multiprocessing`, 14 workers).

## Controls (any failure makes the verdict inconclusive)
* C1 (reproduce 307b on the bump itself, not pole-free): `weilForm(2, h_2) = 0.003322` and `2ĥ_2(0)² = 0.3499` to 1 %;
  at `x = 11`: `0.00020988` and `4.188` to 1 %.
* C2: `|M₀(g_x)| ≤ 10⁻¹⁰ ‖g_x‖₁` at every `x`.
* C3: `ĝ(τ) = (τ² + ¼) ĥ(τ)` against direct quadrature of `g` at `τ ∈ {0, 1, 5, 20}`: relative `10⁻⁸`.
* C4: at every level the eigenvalue `3` (the photon) occurs exactly once, every other `|t| ≤ 2√2 + 10⁻⁹`, `Σ t_i = tr T₂`
  to `10⁻⁸`, imaginary parts `≤ 10⁻⁹`.
* C5: `W(5)` with `A_g` spectral equals `W(5)` with `A_g` by direct autocorrelation: relative `10⁻⁶`.
* C6: `W(x)` at `T = 3000` and `T = 6000` agree to relative `10⁻⁸`.
* C7: `scipy` `k(τ)` against `mpmath` at `τ ∈ {0, 0.5, 3, 40, 900}`: `10⁻¹²`.

## HYPOTHESIS
H (the thesis's transfer, photon fixed): at every window `x`, for `B_exact` or for `B_per`, `|B(p)/W(x) − 1| ≤ 0.1` at
each of the three largest levels.

## WHAT WOULD REFUTE IT
R: at some window `x`, both `B_exact(p)/W(x)` and `B_per(p)/W(x)` lie outside `[1/2, 2]` at each of the three largest
levels.

## Verdict rule
* positive: H holds and every control passes.
* negative: R holds and every control passes.
* inconclusive: anything else.
Reported with no verdict: `B/dim` at every level for all three witnesses (a level-independent `B/dim` means `B` grows like
the dimension and cannot converge to `W` unnormalised); `B_old`'s photon term `2ĝ(0)²` beside `B_exact`'s `2M₀² = 0`.

## NODES
None in the DAG. Context: the intake `RH.BornPhoton.bornWitnessExact`; the thesis's `scaffold_born_tower_transfer`
(`plans_2026-11-01/span/SPAN_AUDIT.md` T13, RH-strength). No statement edited.
