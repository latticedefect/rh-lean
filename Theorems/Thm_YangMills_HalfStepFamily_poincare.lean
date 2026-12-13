-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.HalfStepFamily.poincare
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HalfStepFamily_poincare
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The Poincaré inequality of the family**, with the constant `(√q − 1)²/(q + 1)`. -/
@[blueprint "thm:yangmills-halfstepfamily-poincare"]
theorem poincare [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var u ≤ F.walk.loss u := by p2m_exact_reverting @P2MW.S_YangMills_HalfStepFamily_poincare.solution

end

end YangMills.HalfStepFamily
