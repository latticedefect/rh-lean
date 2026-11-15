-- GENERATED statement from intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean@44ab38ed (whole file; commit 44ab38ed, plans 2026-11-12/tower limit: TowerLimitRealisation) :: RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation
-- (intake copy intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean; laid out at the pin as module Plans.Nov12.TowerLimitRealisation = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation
import Definitions.Def_U63_TowerLimitRealisation
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.TowerLimitRealisation

section
open RH.Thesis

/-- `limitWindowRealisation_statement` implies Mathlib's `RiemannHypothesis`.
Proof path: the tower-limit route; its door, through `toHodgeRealisation` and `rh_of_hodgeRealisation`. -/
@[blueprint "thm:rh-towerlimitrealisation-riemannhypothesis-of-limitwindowrealisation"]
theorem riemannHypothesis_of_limitWindowRealisation (h : limitWindowRealisation_statement) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation.solution

end

end RH.TowerLimitRealisation
