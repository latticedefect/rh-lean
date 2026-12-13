-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.HalfStepFamily.dissipation_ge
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HalfStepFamily_dissipation_ge
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.HalfStepFamily

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The entropy of the family is dissipated at the rate of the gap.** -/
@[blueprint "thm:yangmills-halfstepfamily-dissipation-ge"]
theorem dissipation_ge [Nonempty ι] (h : F.Ramanujan) (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var (fun i => Real.log (f i))
      ≤ F.walk.dissipation f := by p2m_exact_reverting @P2MW.S_YangMills_HalfStepFamily_dissipation_ge.solution

end

end YangMills.HalfStepFamily
