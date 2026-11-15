-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.isolated_upTo
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_isolated_upTo
import Definitions.Def_FoldStep
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- **Up to any height, every rung is isolated**: for each `D` and `T` there is `ε > 0` with every other rung `D''` in `(2, 4]`
within `ε` of `D` definite up to height `T`. -/
@[blueprint "thm:rh-foldstepchase-isolated-upto"]
theorem isolated_upTo (D T : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D'' ≤ 4 → |D'' - D| < ε → D'' ≠ D → RungDefiniteUpTo D'' T := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_isolated_upTo.solution

end

end RH.FoldStepChase
