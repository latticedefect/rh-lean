-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.R_step_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_R_step_le
import Definitions.Def_U64_WalkEntropy
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The second law for one step.** `R(Pf) ≤ R(f)`: Jensen's inequality for the logarithm and stationarity of
the weights. -/
@[blueprint "thm:yangmills-walk-r-step-le"]
theorem R_step_le (f : ι → ℝ) (hf : ∀ i, 0 < f i) : w.R (w.step f) ≤ w.R f := by p2m_exact_reverting @P2MW.S_YangMills_Walk_R_step_le.solution

end

end YangMills.Walk
