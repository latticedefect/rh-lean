-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.smul_sqrtNeg_eq_ite
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_smul_sqrtNeg_eq_ite
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.GluedGenus

section

/-- `σ` multiplies `√-D` by `1` on `Gal(ℚ̄/ℚ(√-D))` and by `-1` off it. On the proof path it computes `σ` on products of
the square roots in `exists_mem_galE_not_mem`. -/
@[blueprint "thm:rh-gluedgenus-smul-sqrtneg-eq-ite"]
theorem smul_sqrtNeg_eq_ite (σ : Field.absoluteGaloisGroup ℚ) (D : ℕ) :
    σ • sqrtNeg D = (if σ ∈ galE D then 1 else -1) * sqrtNeg D := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_smul_sqrtNeg_eq_ite.solution

end

end RH.GluedGenus
