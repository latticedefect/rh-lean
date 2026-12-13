-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Congruence691) :: RH.GluedGenus.isHeckeEigen_cusp16
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean; laid out at the pin as module Plans.Dec12.Congruence691 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isHeckeEigen_cusp16
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_GluedGenus
import Mathlib.Data.Fin.VecNotation

namespace RH.GluedGenus

section

/-- With the gluing hypotheses at every prime, `(405, -286)` is a common eigenvector of all the gluing operators, with
eigen-system `cuspEigen`. -/
@[blueprint "thm:rh-gluedgenus-isheckeeigen-cusp16"]
theorem isHeckeEigen_cusp16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (h : WardBalanced16 nbrOdd) :
    IsHeckeEigen (rank16 nbrOdd) ![405, -286] (cuspEigen nbrOdd) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isHeckeEigen_cusp16.solution

end

end RH.GluedGenus
