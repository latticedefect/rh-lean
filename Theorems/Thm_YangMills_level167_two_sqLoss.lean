-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.level167_two_sqLoss
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_level167_two_sqLoss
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

/-- **At level 167 the loss of a class observable contracts by `8/9` at every half-step of norm 2.** No
hypothesis. -/
@[blueprint "thm:yangmills-level167-two-sqloss"]
theorem level167_two_sqLoss (u : Fin 15 → ℝ) :
    level167_two.walk.sqLoss (level167_two.walk.step u) ≤ 8 / 9 * level167_two.walk.sqLoss u := by p2m_exact_reverting @P2MW.S_YangMills_level167_two_sqLoss.solution

end

end YangMills
