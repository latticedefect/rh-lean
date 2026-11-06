-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.cheb3_disc
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cheb3_disc
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The k-th orbit term squared minus 4 equals 5 times the square of the Fibonacci number $F_{2^{k+1}}$. -/
@[blueprint "thm:thermo47-cheb3-disc"]
theorem cheb3_disc (k : ℕ) : (cheb 3 k) ^ 2 - 4 = 5 * (Nat.fib (2 ^ (k + 1)) : ℤ) ^ 2 := by p2m_exact_reverting @P2MW.S_Thermo47_cheb3_disc.solution

end

end Thermo47
