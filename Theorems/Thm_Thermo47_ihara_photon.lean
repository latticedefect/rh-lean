-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.ihara_photon
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_ihara_photon
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For real `q ≠ 0` and complex `u`, `q u² - (q+1) u + 1 = 0` holds exactly when `u = 1` or `u = 1/q`. -/
@[blueprint "thm:thermo47-ihara-photon"]
theorem ihara_photon {q : ℝ} (hq : q ≠ 0) (u : ℂ) :
    (q : ℂ) * u ^ 2 - ((q + 1 : ℝ) : ℂ) * u + 1 = 0 ↔ u = 1 ∨ u = ((1 / q : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_Thermo47_ihara_photon.solution

end

end Thermo47
