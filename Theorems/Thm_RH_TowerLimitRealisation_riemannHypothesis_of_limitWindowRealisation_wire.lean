-- GENERATED statement from intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean@44ab38ed (whole file; commit 44ab38ed, plans 2026-11-12/tower limit: TowerLimitRealisation) :: RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation_wire
-- (intake copy intake/raw/plans_2026-11-12/tower_limit/TowerLimitRealisation.lean; laid out at the pin as module Plans.Nov12.TowerLimitRealisation = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation_wire
import Definitions.Def_U63_TowerLimitRealisation
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.TowerLimitRealisation

section
open RH.Thesis

/-- `limitWindowRealisation_statement` implies Mathlib's `RiemannHypothesis` through the intake door
`RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap`, whose hypotheses are the fields of `LimitWindowRealisation`.
Proof path: the tower-limit route; the same door as `riemannHypothesis_of_limitWindowRealisation`, read off the wiring
of the Brandt-level limit. -/
@[blueprint "thm:rh-towerlimitrealisation-riemannhypothesis-of-limitwindowrealisation-wire"]
theorem riemannHypothesis_of_limitWindowRealisation_wire (h : limitWindowRealisation_statement) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation_wire.solution

end

end RH.TowerLimitRealisation
