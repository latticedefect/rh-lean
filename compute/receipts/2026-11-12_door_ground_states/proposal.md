# door_ground_states — proposal (registered 2026-11-12, before any computation)

Tom: "its how that margin closed", "Register the test". The margin law was read post hoc off `breathing_ladder_2`'s data
(`intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md`, "How the margin closes"). This run tests it on data not yet seen,
the form of the Connes–van Suijlekom door, and measures that door's hypotheses H2 and H3 numerically. It proves nothing.

## The door (read in Lean)
Intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states` (`plans_2026-11-10/wire_connes/WireConnes.lean`): at a
sequence of levels `x_k`, the Weil matrix `qWeil (x_k)` (archimedean pairing, pole density `2 cosh(y/2)`, prime comb
`−Λ(k)/√k` at `log k`, `k ≤ x`, in the basis `U_n(y) = L^{−1/2} e^{2πiny/L}` on `[0, L]`, `L = log x`), with H2 (a gap `δ_k > 0`
above `lamStar (x_k)` on the vectors orthogonal to the ground state `ξ_k`), H3 (even unit trial vectors, `u_{−i} = u_i`, close
to `ξ_k` with energy below `lamStar + ε`) and `hconv` (the ground states' transforms, rescaled, converge to `Ξ`).

## Objects (fixed before the run)
* Basis: on `[−a, a]`, `a = ½ log x`: the even Legendre basis `P_{2i}(w/a)` (widen_budget's cache) and the odd Legendre basis
  `P_{2i+1}(w/a)`, `i < J`, with an exact odd autocorrelation cache built the same way (`F_ij(v) = ∫_{−1}^{1−v} P_{2i+1}(u)
  P_{2j+1}(u+v) du`, over ℚ). Real coefficients `u_{−n} = u_n` in `U_n` are the functions symmetric about `L/2`, i.e. even in
  `w`; so H3's even sector is the even Legendre sector.
* `M`: the form without its pole term, `Ar + Σ_{m<x} Pr_m` (rung 1, `ζ`) or `Ar + Ar_χ + Σ_{m<x} (1 + χ₋₄(m)) Pr_m` (rung 2,
  `ℚ(i)`), as in `breathing_ladder.py`, in each sector.
* The pole term of `qWeil` on a real function is `∫ 2 cosh(y/2) R(y) dy = 2 A₊ A₋`, `A_± = ∫ g(w) e^{±w/2} dw`, `R` the
  autocorrelation: `+2 (cᵀv)²` on the even sector (`c_i = ∫ P_{2i}(w/a) cosh(w/2) dw`; the thesis's `2 M₀²`), `−2 (sᵀv)²` on the
  odd sector (`s_i = ∫ P_{2i+1}(w/a) sinh(w/2) dw`). The sectors do not couple (cross terms of the autocorrelation cancel; the
  pole term has none). So the door's form is `F_even = M + 2ccᵀ`, `F_odd = M − 2ssᵀ`.
* At each level: the lowest four eigenvalues of `F_even` and of `F_odd` (with respect to the Gram matrix), their eigenvectors,
  and the transforms' zeros on `(0, 40]`: `ĝ(τ) = Σ v_i 2a (−1)^i j_{2i}(aτ)` (even), `Σ v_i 2a (−1)^i j_{2i+1}(aτ)` (odd, the
  factor `i` dropped; `τ = 0` excluded); also the photon-free even eigenvalues (as `breathing_ladder`) for controls C1, C5.
  `μ₁ ≤ μ₂ ≤ …`: the merged spectrum of both sectors.
* `J = 64`, `dps = 70`, `N = 360`. Grids: rung 1 `x = 1.5 + 0.0125 k`, `k = 0 … 200`; rung 2 `x = 2 + 0.05 k`, `k = 0 … 360`.
* Margin law, per series (rung 1 or 2; sector even or odd; the sector's lowest eigenvalue `μ₁^{sec}` and its eigenvector):
  `γ₁ = 14.134725…` (rung 1) or `6.020948…` (rung 2); `z(x)` the transform zero nearest `γ₁`; `d(x) = z(x) − γ₁` (signed);
  the sliding range `D = {grid levels with |d| ≤ 1}`, leaving out levels with `|d| < 10⁻¹⁰` (unresolved); `C(x) = μ₁^{sec}/d`.
  A series qualifies if `D` has at least 20 levels and `max μ₁/min μ₁` over `D` is at least `10³`.

## Disclosure
Seen before: `breathing_ladder_2` (the photon-free even sector at these `J, dps, N`; the margin law there: `C` in 0.6–1.8 on
rung 2 `[5, 20]`, 0.04–0.15 on rung 1 `[2.25, 4]`; the sliding zero above `γ₁` and decreasing), and `2026-10-30_ground_state`
(the thesis's band pencil on rung 1 at `x ≤ 2.99`: `λ_min = 2.487·10⁻⁸` at 2.99, ground-state zero `14.134747`). Not seen: the
odd sector at all; `F_even` beyond 2.99 on rung 1 and anywhere on rung 2. `F_even`'s ground state is tied to the photon-free one
by interlacing (`μ₁^{even} ≤ λ₁^{pf} ≤ μ₂^{even}`), so the two odd series are the independent test.

## HYPOTHESIS
* **ML** (the margin law): in every qualifying series (ML-a) `d > 0` at every level of `D`, (ML-b) `d` does not increase along
  `D` (`d(x_{k+1}) ≤ d(x_k)(1 + 10⁻³)` for consecutive levels of `D`), (ML-c) `max C/min C ≤ 10` over `D`; and both odd series
  qualify.
* **H2d** (the door's gap, numerically): at every rung-1 level, `μ₂ ≥ 1.01 μ₁`.
* **H3d** (the door's even ground state, numerically): at every rung-1 level, `μ₁` is attained in the even sector.

## WHAT WOULD REFUTE IT
* RML: in some qualifying series, ML-a or ML-b fails, or `max C/min C > 100`.
* R2d: at some rung-1 level `μ₂ < (1 + 10⁻⁶) μ₁`. R3d: at some rung-1 level `μ₁^{odd} < 0.99 μ₁^{even}`.

## Verdict rule (two parts; any failed control makes its part inconclusive)
* Part ML: positive if ML holds; negative if RML holds; inconclusive otherwise.
* Part D: positive if H2d and H3d hold; negative if R2d or R3d holds; inconclusive otherwise.
* Reported with no verdict: every series' `D`, `d`, `C`; rung 2's gap and parity of the ground state at every level; the
  levels where the ground state is odd, if any; `F_even`'s `μ₁` at rung 1 `x = 3` beside the band pencil's `2.487·10⁻⁸` at 2.99.

## Controls
* C1: the photon-free even eigenvalues equal `breathing_ladder_2`'s rows at the common levels to relative `10⁻³⁰`.
* C2: at rung 1 `x ∈ {2, 3, 4}` and rung 2 `x ∈ {5, 10, 15, 20}`, `J = 64` against `J = 80`: the four lowest eigenvalues of each
  sector to relative `10⁻²`, and `d` of each sector to relative `2·10⁻²` where `|d| ≥ 10⁻¹⁰`.
* C3: `Ar_χ` two ways to relative `10⁻²⁰` at every rung-2 level, both sectors.
* C4: rung 1, `μ₁^{even} > 0` at every level `x ≤ 3.5` (the sealed `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`:
  the whole Weil form is nonnegative on even windows at levels `≤ 7/2`).
* C5: interlacing `μ₁^{even} ≤ λ₁^{pf} ≤ μ₂^{even}` at every level (relative tolerance `10⁻³⁰`).
* C6: at rung 1 `x = 3` and rung 2 `x = 10`, both sectors, the transform of the ground state by the Bessel formula against
  direct Gauss–Legendre quadrature at `τ = 1, 7, 14, 21`, to relative `10⁻⁸` of `max |ĝ|` on the four points.
* C7: the odd cache is exact: `F_ij(0) = δ_ij · 2/(4i + 3)` and `F_ij(2) = 0` over ℚ for every pair.
* C8: four levels per rung recomputed in reverse order agree to `10⁻⁵⁰`.

## NODES
None in the DAG. Context: intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`,
`riemannHypothesis_of_specialQ_ground_states`, `rh_of_toeplitz_ground_states`; sealed `RH.Thesis.weilForm`,
`RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`. No statement edited.
