-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.loss_eq
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_loss_eq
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

/-- **The loss is what one step removes from the square norm**:
`Σ π_i u_i² − Σ π_i u_i (Pu)_i = ½ Σ c_ij (u_i − u_j)²`. Ward and detailed balance. -/
@[blueprint "thm:yangmills-walk-loss-eq"]
theorem loss_eq (u : ι → ℝ) :
    w.loss u = ∑ i, w.π i * u i ^ 2 - ∑ i, w.π i * (u i * w.step u i) := by p2m_exact_reverting @P2MW.S_YangMills_Walk_loss_eq.solution

end

end YangMills.Walk
