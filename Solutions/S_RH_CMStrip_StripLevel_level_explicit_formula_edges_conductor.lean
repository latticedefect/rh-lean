-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicit.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula_edges_conductor
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_level_explicit_formula_edges_conductor.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_level_explicit_formula_edges', 'RH_CMStrip_StripLevel_logDeriv_Lam_left', 'RH_CMStrip_StripLevel_logDeriv_Lam_left_swap'].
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
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Definitions.Def_RH_CMStrip_LevelInv
import Definitions.Def_RH_CMStrip_ZerosIn
import Theorems.Thm_RH_CMStrip_StripLevel_level_explicit_formula_edges
import Theorems.Thm_RH_CMStrip_StripLevel_logDeriv_Lam_left
import Theorems.Thm_RH_CMStrip_StripLevel_logDeriv_Lam_left_swap
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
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
import Mathlib.Order.Interval.Set.UnorderedInterval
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

/-- **Edge-split form with the left edge in explicit conductor form** (`logDeriv_Lam_left`), under the pointwise
`FreeItems` hypotheses at every point `a + iy`, `y ∈ [−T,T]` of the left edge:
`Λ'/Λ(s) = log(√q/2π) − log((q/N₀)/4π²) − ψ(2−s) − (1+R)'/(1+R)(2−s)`. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_level_explicit_formula_edges_conductor.solution {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (ha : a < -1 / 2) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x)
    (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) (hD : ∀ n < N₀, L.D n = 0)
    (hΓ : ∀ y ∈ Set.uIcc (-T) T, Complex.Gamma ((a : ℂ) + y * I) ≠ 0)
    (hΓ2 : ∀ y ∈ Set.uIcc (-T) T, Complex.Gamma (2 - ((a : ℂ) + y * I)) ≠ 0)
    (hR : ∀ y ∈ Set.uIcc (-T) T, 1 + R L N₀ (2 - ((a : ℂ) + y * I)) ≠ 0)
    (hRd : ∀ y ∈ Set.uIcc (-T) T,
      DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - ((a : ℂ) + y * I))) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ))
              - Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)
              - logDeriv Complex.Gamma (2 - ((a : ℂ) + y * I))
              - logDeriv (fun w => 1 + R L N₀ w) (2 - ((a : ℂ) + y * I)))) := by
  rw [level_explicit_formula_edges L hab hb hT hhor hleft hh]
  congr 1
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [← logDeriv_Lam_left_swap L, logDeriv_Lam_left L N₀ hN₀ hD (by simpa using ha) (hΓ y hy) (hΓ2 y hy)
    (hR y hy) (hRd y hy)]

/-! ### 3. The window form of the level at finite height -/

end StripLevel

end CMStrip
end
end RH
