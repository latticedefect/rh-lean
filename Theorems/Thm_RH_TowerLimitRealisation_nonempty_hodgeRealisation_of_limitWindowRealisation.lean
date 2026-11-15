-- GENERATED statement from intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean@44ab38ed (whole file; commit 44ab38ed, plans 2026-11-12/tower limit: TowerLimitRealisation) :: RH.TowerLimitRealisation.nonempty_hodgeRealisation_of_limitWindowRealisation
-- (intake copy intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean; laid out at the pin as module Plans.Nov12.TowerLimitRealisation = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimitRealisation_nonempty_hodgeRealisation_of_limitWindowRealisation
import Definitions.Def_U63_TowerLimitRealisation
import Definitions.Def_RH_HodgeRealisation

namespace RH.TowerLimitRealisation

section
open RH.Thesis

/-- `limitWindowRealisation_statement` implies that a Hodge realisation exists; with
`RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation` (RH is equivalent to that) it is at least as strong as RH.
Proof path: the tower-limit route; the strength of its open input from below. -/
@[blueprint "thm:rh-towerlimitrealisation-nonempty-hodgerealisation-of-limitwindowrealisation"]
theorem nonempty_hodgeRealisation_of_limitWindowRealisation (h : limitWindowRealisation_statement) :
    Nonempty RH.HodgeRealisation.HodgeRealisation := by p2m_exact_reverting @P2MW.S_RH_TowerLimitRealisation_nonempty_hodgeRealisation_of_limitWindowRealisation.solution

end

end RH.TowerLimitRealisation
