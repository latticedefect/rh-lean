-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.level167_three_dissipation
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_level167_three_dissipation
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills

noncomputable section
open Finset

/-- **At level 167, norm 3, the entropy of a distribution over the fifteen classes is dissipated at the rate
`(√3 − 1)²/4`** times the variance of its logarithm: the thesis's gap `(√3 − 1)²` over the four half-steps. -/
@[blueprint "thm:yangmills-level167-three-dissipation"]
theorem level167_three_dissipation (f : Fin 15 → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt 3 - 1) ^ 2 / 4 * level167_three.walk.var (fun i => Real.log (f i))
      ≤ level167_three.walk.dissipation f := by p2m_exact_reverting @P2MW.S_YangMills_level167_three_dissipation.solution

end

end YangMills
