-- GENERATED statement from intake/raw/plans_2026-11-08/loogle_connections/HarchDischarge.lean@8b655c1f (whole file; commit 8b655c1f, plans 2026-11-08/loogle connections: HarchDischarge) :: sectors_no_harch
-- (intake copy intake/raw/plans_2026-11-08/loogle_connections/HarchDischarge.lean; laid out at the pin as module Plans.Nov08.HarchDischarge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_sectors_no_harch
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Mathlib.NumberTheory.LSeries.RiemannZeta

section
open RH.WeilParity

/-- `RH.WeilParity.riemannHypothesis_of_sectors` without its `harch` hypothesis. -/
@[blueprint "thm:sectors-no-harch"]
theorem sectors_no_harch (hW : WeilCriterion) (heven : EvenSectorPositive) (hodd : OddSectorPositive) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_sectors_no_harch.solution

end
