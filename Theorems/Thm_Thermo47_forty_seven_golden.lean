-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.forty_seven_golden
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_forty_seven_golden
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Thermo47

section
open Real

/-- `(47 : ℝ) = goldenRatio ^ 8 + (goldenRatio ^ 8)⁻¹`. -/
@[blueprint "thm:thermo47-forty-seven-golden"]
theorem forty_seven_golden : (47 : ℝ) = goldenRatio ^ 8 + (goldenRatio ^ 8)⁻¹ := by p2m_exact_reverting @P2MW.S_Thermo47_forty_seven_golden.solution

end

end Thermo47
