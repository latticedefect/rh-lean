-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.fib_twelve
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_fib_twelve
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The Fibonacci number F_12 = 144 = 12², while the Fibonacci numbers F_2, F_6, F_24 are not the squares of 2, 6, 24. -/
@[blueprint "thm:thermo47-fib-twelve"]
theorem fib_twelve : Nat.fib 12 = 144 ∧ 144 = 12 ^ 2 ∧ Nat.fib 2 ≠ 2 ^ 2 ∧ Nat.fib 6 ≠ 6 ^ 2 ∧ Nat.fib 24 ≠ 24 ^ 2 := by p2m_exact_reverting @P2MW.S_Thermo47_fib_twelve.solution

end

end Thermo47
