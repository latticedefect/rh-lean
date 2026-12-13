-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.smul_sqrtNeg_mul_mul_of_iff
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_smul_sqrtNeg_mul_mul_of_iff
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.GluedGenus

section

/-- `σ` fixes `√-D · √-D' · √-D''` when it lies outside an even number of `Gal(ℚ̄/ℚ(√-D))`, `Gal(ℚ̄/ℚ(√-D'))`,
`Gal(ℚ̄/ℚ(√-D''))`. On the proof path: an element moving `√-D √-D' √-D''` lies outside an odd number of them
(`exists_mem_galE_not_mem`). -/
@[blueprint "thm:rh-gluedgenus-smul-sqrtneg-mul-mul-of-iff"]
theorem smul_sqrtNeg_mul_mul_of_iff {D D' D'' : ℕ} {σ : Field.absoluteGaloisGroup ℚ}
    (h : σ ∈ galE D ↔ (σ ∈ galE D' ↔ σ ∈ galE D'')) :
    σ • (sqrtNeg D * sqrtNeg D' * sqrtNeg D'') = sqrtNeg D * sqrtNeg D' * sqrtNeg D'' := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_smul_sqrtNeg_mul_mul_of_iff.solution

end

end RH.GluedGenus
