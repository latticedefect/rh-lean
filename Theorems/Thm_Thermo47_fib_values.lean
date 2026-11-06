-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.fib_values
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_fib_values
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `Nat.fib 2 = 1`, `Nat.fib 4 = 3`, `Nat.fib 8 = 21`, `Nat.fib 16 = 987`. -/
@[blueprint "thm:thermo47-fib-values"]
theorem fib_values : Nat.fib 2 = 1 ∧ Nat.fib 4 = 3 ∧ Nat.fib 8 = 21 ∧ Nat.fib 16 = 987 := by p2m_exact_reverting @P2MW.S_Thermo47_fib_values.solution

end

end Thermo47
