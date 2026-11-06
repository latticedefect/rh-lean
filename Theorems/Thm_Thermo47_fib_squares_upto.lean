-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.fib_squares_upto
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_fib_squares_upto
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For n below 31, the Fibonacci number F_n is a square only for n = 0, 1, 2, 12. -/
@[blueprint "thm:thermo47-fib-squares-upto"]
theorem fib_squares_upto : ∀ n < 31, IsSquare (Nat.fib n) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 12 := by p2m_exact_reverting @P2MW.S_Thermo47_fib_squares_upto.solution

end

end Thermo47
