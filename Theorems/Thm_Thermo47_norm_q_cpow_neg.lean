-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.norm_q_cpow_neg
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_norm_q_cpow_neg
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For real `q > 0` and complex `s`, `‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re)`. -/
@[blueprint "thm:thermo47-norm-q-cpow-neg"]
theorem norm_q_cpow_neg {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ‖((q : ℂ)) ^ (-s)‖ = q ^ (-s.re) := by p2m_exact_reverting @P2MW.S_Thermo47_norm_q_cpow_neg.solution

end

end Thermo47
