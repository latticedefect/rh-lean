-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.ihara_closed_norm
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_ihara_closed_norm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For real `q > 0` with `lam ^ 2 < 4 * q`, every complex root `u` of `q u² - lam u + 1 = 0` satisfies `‖u‖ = 1 / √q`. -/
@[blueprint "thm:thermo47-ihara-closed-norm"]
theorem ihara_closed_norm {q lam : ℝ} (hq : 0 < q) (hl : lam ^ 2 < 4 * q) {u : ℂ}
    (hu : (q : ℂ) * u ^ 2 - (lam : ℂ) * u + 1 = 0) : ‖u‖ = 1 / Real.sqrt q := by p2m_exact_reverting @P2MW.S_Thermo47_ihara_closed_norm.solution

end

end Thermo47
