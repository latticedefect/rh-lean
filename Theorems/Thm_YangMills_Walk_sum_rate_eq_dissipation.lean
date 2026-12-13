-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.sum_rate_eq_dissipation
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_sum_rate_eq_dissipation
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The dissipation identity** (the thesis's "the second law is an identity", for every reversible walk).
For a positive `f`, the rate `Σ π_i ((Pf)_i − f_i)/f_i` is `½ Σ c_ij (f_i − f_j)²/(f_i f_j)`. -/
@[blueprint "thm:yangmills-walk-sum-rate-eq-dissipation"]
theorem sum_rate_eq_dissipation (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∑ i, w.π i * ((w.step f i - f i) / f i) = w.dissipation f := by p2m_exact_reverting @P2MW.S_YangMills_Walk_sum_rate_eq_dissipation.solution

end

end YangMills.Walk
