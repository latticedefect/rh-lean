-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.goldenAngle_t_inv
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_goldenAngle_t_inv
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Thermo47

section
open Real

/-- `goldenRatio - 1 = goldenRatio⁻¹`. -/
@[blueprint "thm:thermo47-goldenangle-t-inv"]
theorem goldenAngle_t_inv : goldenRatio - 1 = goldenRatio⁻¹ := by p2m_exact_reverting @P2MW.S_Thermo47_goldenAngle_t_inv.solution

end

end Thermo47
