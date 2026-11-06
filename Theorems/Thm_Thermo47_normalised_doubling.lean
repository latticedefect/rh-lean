-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.normalised_doubling
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_normalised_doubling
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For nonzero x, $x^{2e}+x^{-2e}=(x^e+x^{-e})^2-2$. -/
@[blueprint "thm:thermo47-normalised-doubling"]
theorem normalised_doubling (x : ℝ) (hx : x ≠ 0) (e : ℕ) :
    x ^ (2 * e) + (x ^ (2 * e))⁻¹ = (x ^ e + (x ^ e)⁻¹) ^ 2 - 2 := by p2m_exact_reverting @P2MW.S_Thermo47_normalised_doubling.solution

end

end Thermo47
