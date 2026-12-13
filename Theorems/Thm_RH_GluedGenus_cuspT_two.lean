-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Congruence691) :: RH.GluedGenus.cuspT_two
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean; laid out at the pin as module Plans.Dec12.Congruence691 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_cuspT_two
import Definitions.Def_U64_Congruence691

namespace RH.GluedGenus

section

/-- The congruence at 2 from the receipt: `t(2) = 45`, cusp eigenvalue `32895 - 691 · 45 = 1800`. -/
@[blueprint "thm:rh-gluedgenus-cuspt-two"]
theorem cuspT_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : cuspT nbrOdd 2 = 45 ∧ cuspEigen nbrOdd 2 = 1800 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_cuspT_two.solution

end

end RH.GluedGenus
