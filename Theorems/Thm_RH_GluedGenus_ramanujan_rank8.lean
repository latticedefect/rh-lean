-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GenusHalfStep.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GenusHalfStep) :: RH.GluedGenus.ramanujan_rank8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GenusHalfStep.lean; laid out at the pin as module Plans.Dec12.GenusHalfStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_ramanujan_rank8
import Definitions.Def_U64_GenusHalfStep
import Definitions.Def_U64_LatticeClasses
import Mathlib.Data.Fintype.Basic

namespace RH.GluedGenus

section
open YangMills

/-- With one class there is no mass-zero vector but `0`, so the bound holds at every `p`. -/
@[blueprint "thm:rh-gluedgenus-ramanujan-rank8"]
theorem ramanujan_rank8 (p : ℕ) : (rank8At p).Ramanujan := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_ramanujan_rank8.solution

end

end RH.GluedGenus
