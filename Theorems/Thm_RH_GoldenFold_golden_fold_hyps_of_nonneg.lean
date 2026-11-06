-- GENERATED statement from intake/raw/plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean@aec2e5fc (whole file; commit aec2e5fc, the sealed golden-fold door is Weil positivity; the linear-fold door) :: RH.GoldenFold.golden_fold_hyps_of_nonneg
-- (intake copy intake/raw/plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean; laid out at the pin as module Plans.Nov06.GoldenFoldVacuous = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenFold_golden_fold_hyps_of_nonneg
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenFold

section
open RH.Thesis

/-- If `0 ≤ weilForm x g` for all `x > 1` and level-`x` windows `g`, then there are `A : ℝ → (ℝ → ℝ) → ℝ` and `K : ℝ → ℝ → ℝ` with `‖K x v‖ ≤ φ⁻¹ * ‖v‖` and `weilForm x g = ‖A x g‖^2 - ‖K x (A x g)‖^2`, namely `A = √weilForm` and `K = 0`; so these nonlinear golden-fold hypotheses follow from Weil positivity on windows and `φ` plays no role. -/
@[blueprint "thm:rh-goldenfold-golden-fold-hyps-of-nonneg"]
theorem golden_fold_hyps_of_nonneg (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) :
    ∃ (A : ℝ → (ℝ → ℝ) → ℝ) (K : ℝ → ℝ → ℝ),
      (∀ x : ℝ, 1 < x → ∀ v : ℝ, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖) ∧
      (∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) := by p2m_exact_reverting @P2MW.S_RH_GoldenFold_golden_fold_hyps_of_nonneg.solution

end

end RH.GoldenFold
