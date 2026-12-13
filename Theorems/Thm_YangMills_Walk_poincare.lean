-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.Walk.poincare
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_poincare
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **A gap gives a Poincaré inequality.** If one step contracts the square norm by `r²` off the constants, the
loss `½ Σ c_ij (u_i − u_j)²` is at least `(1 − r)` times the variance. -/
@[blueprint "thm:yangmills-walk-poincare"]
theorem poincare [Nonempty ι] {r : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (u : ι → ℝ) :
    (1 - r) * w.var u ≤ w.loss u := by p2m_exact_reverting @P2MW.S_YangMills_Walk_poincare.solution

end

end YangMills.Walk
