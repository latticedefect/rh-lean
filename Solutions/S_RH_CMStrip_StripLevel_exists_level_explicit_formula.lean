-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LeftEdge.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.exists_level_explicit_formula
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['exists_window'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_exists_level_explicit_formula.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_exists_rect_boundary_zero_free', 'RH_CMStrip_StripLevel_level_explicit_formula_edges_unconditional'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 3 (gen.py --units unit2,unit3 --wave 3).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_CMStrip_Window
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_Qlevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_CMStrip_Rmaj
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Definitions.Def_RH_CMStrip_LevelInv
import Definitions.Def_RH_CMStrip_ZerosIn
import Definitions.Def_RH_CMStrip_Aleft
import Theorems.Thm_RH_CMStrip_StripLevel_exists_rect_boundary_zero_free
import Theorems.Thm_RH_CMStrip_StripLevel_level_explicit_formula_edges_unconditional
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelExplicit.lean
namespace RH

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta
open RH.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 1. The rectangle and its zeros -/

/-- **Existence of the window.** For `a ≤ b` with `9/2 < b` and every `T₀` there is `T ∈ [T₀, T₀+1]` with `Λ ≠ 0` on
both horizontal segments (`exists_rect_boundary_zero_free`); with `hleft` this is exactly the hypothesis package of
the theorems above. -/
private theorem exists_window (a b T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0 :=
  exists_rect_boundary_zero_free L a b T₀

/-! ### 3. The window form of the level at finite height -/

end StripLevel

end CMStrip
end
end RH


-- ---- from LeftEdge.lean
namespace RH

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta
open RH.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 0. A first nonzero dual index exists -/

/-! ### 1. The remainder `R` tends to `0` -/

/-! ### 2. `Λ ≠ 0` far to the left -/

/-! ### 3. The explicit formula without `hleft` -/

/-- **The finite-height explicit formula, unconditionally.** For `a ≤ A_L`, `9/2 < b`, `0 ≤ T₀`, there is
`T ∈ [T₀, T₀+1]` such that for every `h` differentiable on the rectangle the edge-split formula holds. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_exists_level_explicit_formula.solution {a b : ℝ} (ha : a ≤ Aleft L) (hb : 9 / 2 < b) {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧ ∀ h : ℂ → ℂ,
      (∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) →
      2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
        hEdge L a b (-T) h - hEdge L a b T h
          + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
              (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
                - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
          - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
              (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I)))) := by
  obtain ⟨T, h1, h2, hhor⟩ := exists_window L a b T₀
  exact ⟨T, h1, h2, fun h hh =>
    level_explicit_formula_edges_unconditional L ha hb (hT₀.trans h1) hhor hh⟩

end StripLevel

end CMStrip
end
end RH
