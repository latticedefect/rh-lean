-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.goldenAngle_t_mem
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_goldenAngle_t_mem
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Thermo47

section
open Real

/-- `0 < goldenRatio - 1` and `goldenRatio - 1 < 1`. -/
@[blueprint "thm:thermo47-goldenangle-t-mem"]
theorem goldenAngle_t_mem : 0 < goldenRatio - 1 ∧ goldenRatio - 1 < 1 := by p2m_exact_reverting @P2MW.S_Thermo47_goldenAngle_t_mem.solution

end

end Thermo47
