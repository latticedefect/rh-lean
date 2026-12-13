-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.eq_of_isSquare_mul
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_eq_of_isSquare_mul
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Squarefree.Basic

namespace RH.GluedGenus

section

/-- Two squarefree numbers whose product is a square are equal. On the proof path it turns distinct squarefree `D`,
`D'` into the hypothesis `¬ IsSquare (D * D')` of `exists_mem_galE_not_mem`. -/
@[blueprint "thm:rh-gluedgenus-eq-of-issquare-mul"]
theorem eq_of_isSquare_mul {D D' : ℕ} (hD : Squarefree D) (hD' : Squarefree D') (h : IsSquare (D * D')) :
    D = D' := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_eq_of_isSquare_mul.solution

end

end RH.GluedGenus
