-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.integral_points_open
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_integral_points_open
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice

namespace Thermo47

section
open Real

/-- For an integer `t` with `|t| < 2`, `t = -1 ∨ t = 0 ∨ t = 1`. -/
@[blueprint "thm:thermo47-integral-points-open"]
theorem integral_points_open (t : ℤ) (h : |t| < 2) : t = -1 ∨ t = 0 ∨ t = 1 := by p2m_exact_reverting @P2MW.S_Thermo47_integral_points_open.solution

end

end Thermo47
