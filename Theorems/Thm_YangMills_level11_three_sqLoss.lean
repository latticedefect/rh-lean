-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.level11_three_sqLoss
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_level11_three_sqLoss
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills

noncomputable section
open Finset

/-- **and by `3/4` at every half-step of norm 3.** -/
@[blueprint "thm:yangmills-level11-three-sqloss"]
theorem level11_three_sqLoss (u : Fin 2 → ℝ) :
    level11_three.walk.sqLoss (level11_three.walk.step u) ≤ 3 / 4 * level11_three.walk.sqLoss u := by p2m_exact_reverting @P2MW.S_YangMills_level11_three_sqLoss.solution

end

end YangMills
