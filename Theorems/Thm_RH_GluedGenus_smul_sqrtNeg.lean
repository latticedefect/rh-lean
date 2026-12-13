-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.smul_sqrtNeg
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_smul_sqrtNeg
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.GluedGenus

section

/-- Every `σ ∈ Gal(ℚ̄/ℚ)` sends `√-D` to `√-D` or `-√-D`: both square to `-D`. -/
@[blueprint "thm:rh-gluedgenus-smul-sqrtneg"]
theorem smul_sqrtNeg (σ : Field.absoluteGaloisGroup ℚ) (D : ℕ) :
    σ • sqrtNeg D = sqrtNeg D ∨ σ • sqrtNeg D = -sqrtNeg D := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_smul_sqrtNeg.solution

end

end RH.GluedGenus
