# photon_inheritance — proposal (registered 2026-11-15, before any computation)

Tom: "so what does the photon do at the widening step", "Yes, test it" (to: test whether the photon's margin at one level
bounds the photon-free minimum one level up). Context: the open statement `RH.Stitch.TransferStep.widen_core_ge_three`
(`PFLevel n ⟹ PFLevel (n+1)`); sealed `weilForm_eq_kernel_photon`, `weilForm_eq_of_le` (the level forms are one form on nested
window spaces); intake `RH.Sections` (`plans_2026-11-14/sections/`).

## What the record has (read 2026-11-14/15)
* `2026-10-30_photon_index` (POS): the pole-free form `W_x − 2M₀M₀ᵀ` has exactly one negative direction at every level tested
  (`−2.165` at `x = 2.99`, `−3.099` at `4.48`, …), the full form none; controls with `L(χ₋₄)`, Davenport–Heilbronn, scaled primes.
* `2026-10-30_photon_norm` (POS): the pole's coefficient is saturated (`ν = 1.000000` at every level): no slack in the photon.
* `2026-11-01_widen_budget` (NEG for its candidate inequalities): at every level the resolvent `R = cᵀA₀⁻¹c` is `−½` to the
  printed digits, `μ₁(A₀) = λ` to four digits; margins `1 + 2R = −4.24·10⁻⁸, −5.48·10⁻¹³, −6.5·10⁻¹⁸` at levels 3, 4, 5 and
  photon-free minima `λ = 0.5470, 9.451·10⁻⁴, 9.855·10⁻⁸, 3.126·10⁻¹²` at levels 2, 3, 4, 5 (converged at 2 and 3 only);
  its level-to-level candidates used the projection onto the lower window space, not the photon.
* `2026-11-01_parity_gap` (MIXED), `2026-11-08_dedekind_gaussian_ladder` (inconclusive), `2026-10-26_kappa_resonance`
  (negative), `2026-11-12_breathing_ladder` (inconclusive): the minima and low eigenvectors along the levels.
* `2026-11-14_step_domination_v2` (NEG), by-product: the full form's least value is `5.8·10⁻⁸` at level 3 and about `9·10⁻¹³`
  at level 4, against photon-free minima `1.1·10⁻⁷` at level 4 and `4·10⁻¹²` at level 5.
No run has compared the full form at one level with the photon-free form at another.

## The question
Let `W` be the Weil form on windows, `V_x` the windows of level `x`, `λ_full(x) = min W(g)/‖g‖²` over `V_x` (the photon's
margin as an eigenvalue) and `λ_PF(x)` the same minimum over the photon-free windows of `V_x`. Is the photon-free minimum one
level up bounded below by the full minimum, `λ_PF(x+1) ≥ λ_full(x)`, and how much widening is one photon worth?

## Objects (fixed before the run)
* Basis of `V_x` as in `step_domination_v2`: the box and `cos(2πkw/L)(1 − (2w/L)²)²`, `L = log x`, sizes `N = 48, 64`;
  matrices by the symbol integrals on `0 ≤ τ ≤ 2000`, step `0.005`, box–box from the form itself.
* Levels `x = 2.0, 2.1, …, 5.5`. Per level and size: `λ_full`, `λ_PF`, the least and second eigenvalues `μ₀, μ₁` of the
  pole-free form, `R = cᵀA₀⁻¹c` and the margin `−(1 + 2R)`, the full minimiser's `M₀(g)²/‖g‖²`.
* A value is *resolved* if it is `≥ 5·10⁻¹³` and the two sizes agree within 25%.
* `x*(x)`: the level at which `λ_PF(x*) = λ_full(x)`, by log-linear interpolation of `λ_PF` on the grid (`N = 64`).
* Overlap `o(x)` at `x = 2.5, 3, 3.5, 4`: `|⟨g_x, h_{x+1}⟩|/(‖g_x‖‖h_{x+1}‖)`, `g_x` the full minimiser at level `x` (extended
  by zero), `h_{x+1}` the photon-free minimiser at level `x+1`.

## Hypotheses and decision rules
* **H1 (the bound):** at every grid level `x ≤ 4.5` where `λ_full(x)` and `λ_PF(x+1)` are both resolved,
  `λ_PF(x+1) ≥ λ_full(x)`. Registered expectation: yes, with a ratio between 1.5 and 10.
* **H2 (what a photon is worth):** `1.0 ≤ x*(x) − x ≤ 1.5` at every such level. Registered expectation: yes.
* **H3 (the mechanism I proposed):** the photon-free minimiser one level up is the lower level's full minimiser made
  photon-free: SUPPORTED if `o(x) ≥ 0.7` at all four levels, otherwise NOT. No expectation registered beyond my reading.
* VERDICT: POS if H1 holds at every resolved level, at least ten levels are resolved, and the controls pass; NEG if H1 fails
  at a resolved level; INCONCLUSIVE otherwise. H2, H3 and the ratio `λ_PF(x+1)/(−(1+2R(x)))` are reported.

## Controls
* **C1 (earlier values, `N = 64`):** `λ_PF(3) ∈ [9.3·10⁻⁴, 1.0·10⁻³]`, `λ_PF(4) ∈ [9.0·10⁻⁸, 1.2·10⁻⁷]`,
  `λ_PF(5) ∈ [2.8·10⁻¹², 4.5·10⁻¹²]` (`widen_budget`); `−(1 + 2R(3)) ∈ [3.0·10⁻⁸, 5.5·10⁻⁸]`; `μ₀(3) ∈ [−2.25, −2.10]`
  (`photon_index`, `−2.165` at `x = 2.99`).
* **C2 (range of `τ`):** with `0 ≤ τ ≤ 4000` at `x = 3, 4, 5` (`N = 48`): resolved `λ_PF`, `λ_full` change by less than 5%.
* **C3 (interlacing):** `λ_full ≤ λ_PF ≤` the second eigenvalue of the full form, at every level and size (`10⁻¹³`).
* **C4 (levels nested):** along the grid `λ_PF` and `λ_full` do not increase by more than 10% between neighbours where resolved.

## Disclosure
Seen before this registration: the numbers quoted above. Nothing has been computed on the grid. My reading of the pattern
(the photon's near-zero direction, made photon-free with the new room, is the next level's weakest direction) is H3; the
correction needed to cancel a pole moment `m` inside a strip of width `δ` has norm at least of order `|m|/√δ`, so H3 can
hold only if the full minimiser's pole moment is small, which is not known and is reported.
