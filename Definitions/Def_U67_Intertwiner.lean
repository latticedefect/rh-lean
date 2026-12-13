-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Intertwiner) :: RH.GluedGenus.conjE
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean; laid out at the pin as module Plans.Dec12.Intertwiner = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Theorems.Thm_RH_GluedGenus_index_galE

namespace RH.GluedGenus

section
variable {n ℓ D : ℕ} [Fact ℓ.Prime]

/-- Conjugation by `g₀` on `Gal(ℚ̄/ℚ(√-D))` (a normal subgroup: index 2). -/
noncomputable def conjE (hD : 0 < D) (g0 : Field.absoluteGaloisGroup ℚ) : galE D →* galE D where
  toFun h := ⟨g0 * h * g0⁻¹, (Subgroup.normal_of_index_eq_two (index_galE hD)).conj_mem h h.2 g0⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp only [Subgroup.coe_mul]; group

end

end RH.GluedGenus
