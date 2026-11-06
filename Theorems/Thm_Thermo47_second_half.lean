-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.second_half
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_second_half
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For reals `t < 2`, `u^2 + t*u*(v-u) + (v-u)^2 = (2-t) * (u^2 - u*v + (1/(2-t)) * v^2)`. -/
@[blueprint "thm:thermo47-second-half"]
theorem second_half (t u v : ℝ) (ht : t < 2) :
    u ^ 2 + t * u * (v - u) + (v - u) ^ 2 = (2 - t) * (u ^ 2 - u * v + (1 / (2 - t)) * v ^ 2) := by p2m_exact_reverting @P2MW.S_Thermo47_second_half.solution

end

end Thermo47
