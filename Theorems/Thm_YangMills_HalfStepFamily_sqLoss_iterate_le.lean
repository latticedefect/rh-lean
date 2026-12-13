-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.HalfStepFamily.sqLoss_iterate_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HalfStepFamily_sqLoss_iterate_le
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

@[blueprint "thm:yangmills-halfstepfamily-sqloss-iterate-le"]
theorem sqLoss_iterate_le [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) (k : ℕ) :
    F.walk.sqLoss (F.walk.step^[k] u) ≤ F.kappa ^ k * F.walk.sqLoss u := by p2m_exact_reverting @P2MW.S_YangMills_HalfStepFamily_sqLoss_iterate_le.solution

end

end YangMills.HalfStepFamily
