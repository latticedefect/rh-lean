-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.orbit_forms_in_Q_sqrt5
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_orbit_forms_in_Q_sqrt5
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `3^2-4 = 5*1^2`, `7^2-4 = 5*3^2`, `47^2-4 = 5*21^2`, `2207^2-4 = 5*987^2` in `ℤ`. -/
@[blueprint "thm:thermo47-orbit-forms-in-q-sqrt5"]
theorem orbit_forms_in_Q_sqrt5 :
    (3 : ℤ) ^ 2 - 4 = 5 * 1 ^ 2 ∧ (7 : ℤ) ^ 2 - 4 = 5 * 3 ^ 2 ∧ (47 : ℤ) ^ 2 - 4 = 5 * 21 ^ 2 ∧
      (2207 : ℤ) ^ 2 - 4 = 5 * 987 ^ 2 := by p2m_exact_reverting @P2MW.S_Thermo47_orbit_forms_in_Q_sqrt5.solution

end

end Thermo47
