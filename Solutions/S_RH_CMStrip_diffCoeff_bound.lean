-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.diffCoeff_bound
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_diffCoeff_bound.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_rpow_three_halves_le_sq', 'RH_CMWindow_Level_norm_coeff_le'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Theorems.Thm_RH_CMStrip_rpow_three_halves_le_sq
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from StripTendsto.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

lemma _root_.P2MW.S_RH_CMStrip_diffCoeff_bound.solution (Lv : StripLevel T)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2) (n : ℕ) :
    ‖diffCoeff Lv n‖ ≤ 12 * (n : ℝ) ^ 2 := by
  unfold diffCoeff
  calc ‖Lv.coeff n - 6 * T.a n‖
      ≤ ‖Lv.coeff n‖ + ‖6 * T.a n‖ := norm_sub_le _ _
    _ ≤ 6 * (n : ℝ) ^ 2 + 6 * (1 * (n : ℝ) ^ 2) := by
        gcongr
        · exact (Lv.norm_coeff_le n).trans (by gcongr; exact rpow_three_halves_le_sq n)
        · rw [norm_mul]; simp only [Complex.norm_ofNat]; linarith [ha n]
    _ = 12 * (n : ℝ) ^ 2 := by ring

/-! ### The sequence of levels -/

end CMStrip

end

end RH
