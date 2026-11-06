-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.lcm_general
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_lcm_general
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For coprime natural numbers `a` and `b`, `Nat.lcm a b = a * b`. -/
@[blueprint "thm:thermo47-lcm-general"]
theorem lcm_general (a b : ℕ) (h : Nat.Coprime a b) : Nat.lcm a b = a * b := by p2m_exact_reverting @P2MW.S_Thermo47_lcm_general.solution

end

end Thermo47
