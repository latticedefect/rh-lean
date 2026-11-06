-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.phase_cycle
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_phase_cycle
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `143 = 12 ^ 2 - 1` and `143 = 11 * 13`. -/
@[blueprint "thm:thermo47-phase-cycle"]
theorem phase_cycle : (143 : ℕ) = 12 ^ 2 - 1 ∧ (143 : ℕ) = 11 * 13 := by p2m_exact_reverting @P2MW.S_Thermo47_phase_cycle.solution

end

end Thermo47
