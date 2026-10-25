-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_BrandtProbe_DualRow: DualRow.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-! ### Named inputs -/

/-- **The level's Fricke dual, per row (named input).** `D r n = ⟪P_r, T n W P_r⟫` with `W` the level involution
(Frobenius on supersingular `j`); it vanishes on the window and satisfies the theta functional equation (exact in
Sage at `ε = −1` to 1e−16). This is the duality identity that is to play OpenAI's Poisson step: the completed function
is `∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`, two sums of length `≈ √p` inside a window `≈ p/|D|`. -/
structure DualRow (F : RowFamily B T) where
  D : F.R → ℕ → ℂ
  q : ℝ
  q_pos : 0 < q
  dual_window : ∀ r n, n < F.N → D r n = 0
  /-- The dual coefficients have the weight-2 growth bound (as `CMStrip.StripLevel.dual_bound`). -/
  dual_bound : ∀ r n, ‖D r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)
  fricke : ∀ r (y : ℝ), 0 < y →
    Theta.theta (fun n => B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)) q (1 / y) =
      -((y : ℂ) ^ 2) * Theta.theta (D r) q y

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
