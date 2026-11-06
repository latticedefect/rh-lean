-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.ico_inner_edge
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_ico_inner_edge
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Thermo47

section
open Real
open Real

/-- `0*0 + 1*(-1) + goldenRatio*goldenRatio = goldenRatio` in `ℝ`. -/
@[blueprint "thm:thermo47-ico-inner-edge"]
theorem ico_inner_edge : (0 : ℝ) * 0 + 1 * (-1) + goldenRatio * goldenRatio = goldenRatio := by p2m_exact_reverting @P2MW.S_Thermo47_ico_inner_edge.solution

end

end Thermo47
