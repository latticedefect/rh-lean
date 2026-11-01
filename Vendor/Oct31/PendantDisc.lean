-- VENDORED from intake/raw/plans_2026-10-31/ricci/PendantDisc.lean@591b577 (namespace RH.Thesis.Ricci): the module laid out at Gate A as Plans.Oct31.PendantDisc, minus the
-- declarations frozen in [], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Mathlib.Tactic

/-!
# The integer part of the pendant lemma (2026-10-31)
A pendant of the supersingular 2-isogeny graph carries a non-scalar endomorphism of degree 2 (a loop) or 4 (two distinct
2-isogenies to one neighbour, `φ̂₁ ∘ φ₂`). Its trace `t` satisfies `t² < 4·deg`, so the order it generates has discriminant
in `{-8, -7, -4}` or `{-16, -15, -12, -7}`. Everything else in the lemma (Deuring lifting, class numbers, reduction of
CM `j`) is not in Mathlib; see `compute/receipts/2026-10-31_flip_pendants/proposal.md`. LSP-checked, pure trio. Intake.
-/

namespace RH.Thesis.Ricci

theorem loop_disc_vendored (t : ℤ) (h : t ^ 2 < 8) : t ^ 2 - 8 ∈ ({-8, -7, -4} : Finset ℤ) := by
  have h1 : -3 < t := by nlinarith
  have h2 : t < 3 := by nlinarith
  interval_cases t <;> decide

theorem deg4_disc_vendored (t : ℤ) (h : t ^ 2 < 16) : t ^ 2 - 16 ∈ ({-16, -15, -12, -7} : Finset ℤ) := by
  have h1 : -4 < t := by nlinarith
  have h2 : t < 4 := by nlinarith
  interval_cases t <;> decide

/-- `-12 = 2²·(-3)`, `-16 = 2²·(-4)`, and `-15` is squarefree (fundamental): the one discriminant on the list whose
field `ℚ(√-15)` has class number 2 (its ring class field contains `√5`). -/
theorem disc_conductors_vendored : (-12 : ℤ) = 2 ^ 2 * (-3) ∧ (-16 : ℤ) = 2 ^ 2 * (-4) ∧
    ¬ ∃ f : ℤ, 1 < f ^ 2 ∧ f ^ 2 ∣ 15 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨f, hf, hd⟩
  have hle : f ^ 2 ≤ 15 := Int.le_of_dvd (by norm_num) hd
  have h1 : -4 < f := by nlinarith
  have h2 : f < 4 := by nlinarith
  interval_cases f <;> simp_all

end RH.Thesis.Ricci
