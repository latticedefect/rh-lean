-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.integral_points
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_integral_points
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The only integers t in [0,1] are 0 and 1, with $t^2-4$ equal to -4 and -3. -/
@[blueprint "thm:thermo47-integral-points"]
theorem integral_points (t : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t = 0 ∧ t ^ 2 - 4 = -4) ∨ (t = 1 ∧ t ^ 2 - 4 = -3) := by p2m_exact_reverting @P2MW.S_Thermo47_integral_points.solution

end

end Thermo47
