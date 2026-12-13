-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.eigenvalue_rank8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_eigenvalue_rank8
import Definitions.Def_U64_GluedGenus
import Mathlib.Data.Nat.Prime.Defs

namespace RH.GluedGenus

section

/-- An eigen-system of the rank-8 gluing has eigenvalue `e8Neighbours p` at every prime `p`. -/
@[blueprint "thm:rh-gluedgenus-eigenvalue-rank8"]
theorem eigenvalue_rank8 {f : rank8.ι → ℚ} {a : ℕ → ℚ} (h : IsHeckeEigen rank8 f a) {p : ℕ} (hp : p.Prime) :
    a p = e8Neighbours p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_eigenvalue_rank8.solution

end

end RH.GluedGenus
