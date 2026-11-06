-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.lucas_sq_sub
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_lucas_sq_sub
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- $L_n^2-5F_n^2=4(-1)^n$. -/
@[blueprint "thm:thermo47-lucas-sq-sub"]
theorem lucas_sq_sub (n : ℕ) : (lucas n) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1) ^ n := by p2m_exact_reverting @P2MW.S_Thermo47_lucas_sq_sub.solution

end

end Thermo47
