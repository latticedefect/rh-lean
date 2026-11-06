-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.cheb3_disc_values
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cheb3_disc_values
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- $3^2-4=5\cdot1^2$, $7^2-4=5\cdot3^2$, $47^2-4=5\cdot21^2$, $2207^2-4=5\cdot987^2$. -/
@[blueprint "thm:thermo47-cheb3-disc-values"]
theorem cheb3_disc_values :
    (3 : ℤ) ^ 2 - 4 = 5 * 1 ^ 2 ∧ (7 : ℤ) ^ 2 - 4 = 5 * 3 ^ 2 ∧ (47 : ℤ) ^ 2 - 4 = 5 * 21 ^ 2 ∧
      (2207 : ℤ) ^ 2 - 4 = 5 * 987 ^ 2 := by p2m_exact_reverting @P2MW.S_Thermo47_cheb3_disc_values.solution

end

end Thermo47
