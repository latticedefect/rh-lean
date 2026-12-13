-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.dissipation_nonneg
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_dissipation_nonneg
import Definitions.Def_U64_WalkEntropy
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

@[blueprint "thm:yangmills-walk-dissipation-nonneg"]
lemma dissipation_nonneg (f : ι → ℝ) (hf : ∀ i, 0 < f i) : 0 ≤ w.dissipation f := by p2m_exact_reverting @P2MW.S_YangMills_Walk_dissipation_nonneg.solution

end

end YangMills.Walk
