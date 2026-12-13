-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.Walk.sqLoss_step_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_Walk_sqLoss_step_le
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The loss contracts at every step, for every observable.** If one step contracts the square norm by `κ ≤ 1`
off the constants, the loss of each step is at most `κ` times the loss of the step before. Nothing is subtracted
from the observable: the constants drop out. This is the statement `WordLossContraction` asks of the mixed
theory, for a walk. -/
@[blueprint "thm:yangmills-walk-sqloss-step-le"]
theorem sqLoss_step_le [Nonempty ι] {κ : ℝ} (hκ1 : κ ≤ 1) (hc : w.Contracts κ) (u : ι → ℝ) :
    w.sqLoss (w.step u) ≤ κ * w.sqLoss u := by p2m_exact_reverting @P2MW.S_YangMills_Walk_sqLoss_step_le.solution

end

end YangMills.Walk
