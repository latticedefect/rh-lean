-- VENDORED from intake/raw/plans_2026-11-01/paths/Shedding.lean@faa12fc1 (whole file; commit faa12fc1, the shed form of the completed zeta): the module laid out at Gate A as Plans.Nov01.Shedding, minus the
-- declarations frozen in [], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Definitions.Def_RH_Thesis_GraphCasimir

/-!
# Gravity sheds the photon (2026-11-01)
Tom: "that's why gravity sheds the photon", "that's my best guess on how it works", "take a shot in lean".

His picture: one cell (the throat), the involution choosing one gauge, the photon shed, the rest locked above a floor by
the surrounding cells. The exact pieces proved here, on Mathlib's `completedRiemannZeta` and the sealed Casimir
`C(s) = s(1 − s)` (`RH.Thesis.GraphCasimir.casimir`):
* `casimir_mul_completed_vendored`: `C·Λ = C·Λ₀ − 1`. The Casimir gauge cancels both photon poles, and the photon leaves exactly `1`.
* `xi_eq_neg_half_casimir_vendored`: `ξ = −½ · C · Γ_ℝ · ζ`. The completion is gravity (`Γ_ℝ`, the throat factor) times the
  Casimir gauge, which vanishes exactly on the photon (`C(0) = C(1) = 0`).
* `zeta_eq_zero_iff_shed_vendored`, `leaf_iff_shed_vendored`: right of the line, a zero of `ζ` is exactly the balance `C·Λ₀ = 1`. The leaf is
  "the shed balance never happens off the line". Since `C·Λ₀ − 1 = −2ξ`, this restates the leaf: the lock is still open.
-/

namespace RH.Paths.Shedding

open Complex
open RH.Thesis.GraphCasimir (casimir)

/-- **Gravity sheds the photon.** Multiplying the completed zeta `Λ = Γ_ℝ·ζ` by the Casimir `C(s) = s(1−s)` leaves the
entire function `C·Λ₀` minus exactly `1`: the two photon poles `1/s + 1/(1−s)` times `C(s)` are `(1 − s) + s = 1`. -/
theorem casimir_mul_completed_vendored (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    casimir s * completedRiemannZeta s = casimir s * completedRiemannZeta₀ s - 1 := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm_vendored h1)
  rw [completedRiemannZeta_eq]
  unfold casimir
  field_simp
  ring

/-- `ξ(s) = ½ s(s−1) Λ(s) = −½ · C(s) · Γ_ℝ(s) · ζ(s)`: the completion of `ζ` is gravity (`Γ_ℝ`) times the Casimir gauge. -/
theorem xi_eq_neg_half_casimir_vendored (s : ℂ) (hre : 0 < s.re) :
    s * (s - 1) / 2 * completedRiemannZeta s = -(1 / 2) * casimir s * Gammaℝ s * riemannZeta s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hre
  rw [riemannZeta_def_of_ne_zero h0]
  have hG := Gammaℝ_ne_zero_of_re_pos hre
  unfold casimir
  field_simp
  ring

/-- **The lock, in shed form.** In the right half-plane, `ζ(s) = 0` exactly when the shed balance `C(s)·Λ₀(s) = 1`
holds: the photon's `1` is balanced by the Casimir-weighted entire part. -/
theorem zeta_eq_zero_iff_shed_vendored (s : ℂ) (hre : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = 0 ↔ casimir s * completedRiemannZeta₀ s = 1 := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hre
  have hG := Gammaℝ_ne_zero_of_re_pos hre
  have hC : casimir s ≠ 0 := by
    unfold casimir
    exact mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm_vendored h1))
  rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff, or_iff_left hG, ← sub_eq_zero (b := (1 : ℂ)),
    ← casimir_mul_completed_vendored s h0 h1, mul_eq_zero, or_iff_right hC]

/-- **RH (the leaf) in shed form.** No zero of `ζ` right of the line ⟺ the shed balance `C·Λ₀ = 1` never happens there. -/
theorem leaf_iff_shed_vendored :
    (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) ↔
      (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → casimir s * completedRiemannZeta₀ s ≠ 1) := by
  refine forall_congr' fun s => imp_congr_right fun hs => imp_congr_right fun h1 => ?_
  exact not_congr (zeta_eq_zero_iff_shed_vendored s (by linarith) h1)

end RH.Paths.Shedding
