-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.mem_galE_of_mul
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_mem_galE_of_mul
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.GluedGenus

section

/-- **The product of three signs.** If `D D' D'' = s² D'''` with `s ≠ 0`, and `σ` fixes the product
`√-D · √-D' · √-D''`, then `σ` fixes `√-D'''`: that product is `±s √-D'''`, since both square to `-s² D'''`. So
`χ_{D'''} = χ_D χ_{D'} χ_{D''}` on `Gal(ℚ̄/ℚ)`. On the proof path it places the fourth field of `sign_eq_four_fields`. -/
@[blueprint "thm:rh-gluedgenus-mem-gale-of-mul"]
theorem mem_galE_of_mul {D D' D'' D''' s : ℕ} (hs : D * D' * D'' = s ^ 2 * D''') (hs0 : s ≠ 0)
    (σ : Field.absoluteGaloisGroup ℚ)
    (h : (σ • sqrtNeg D) * (σ • sqrtNeg D') * (σ • sqrtNeg D'') = sqrtNeg D * sqrtNeg D' * sqrtNeg D'') :
    σ ∈ galE D''' := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_mem_galE_of_mul.solution

end

end RH.GluedGenus
