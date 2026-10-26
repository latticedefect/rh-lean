-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicit.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula_edges
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['rectIntegral_Lam_edges'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_level_explicit_formula_edges.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_boundary_zero_free', 'RH_CMStrip_StripLevel_level_explicit_formula', 'RH_CMStrip_StripLevel_logDeriv_Lam_left_swap', 'RH_CMStrip_StripLevel_logDeriv_Lam_right'].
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
import Theorems.Thm_RH_CMStrip_StripLevel_boundary_zero_free
import Theorems.Thm_RH_CMStrip_StripLevel_level_explicit_formula
import Theorems.Thm_RH_CMStrip_StripLevel_logDeriv_Lam_left_swap
import Theorems.Thm_RH_CMStrip_StripLevel_logDeriv_Lam_right
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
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

/-- **The four edges of `rectIntegral`** for `h · Λ'/Λ`, in the `hEdge` form, before any rewriting of the vertical
edges: bottom `hEdge (−T)`, minus top `hEdge T`, plus `i ·` right, minus `i ·` left. -/
private theorem rectIntegral_Lam_edges (a b T : ℝ) (h : ℂ → ℂ) :
    rectIntegral (fun s => h s * logDeriv L.Lam s) (llc a T) (urc b T) =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) * logDeriv L.Lam ((b : ℂ) + y * I))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) * logDeriv L.Lam ((a : ℂ) + y * I)) := by
  simp only [rectIntegral, hEdge, llc_re, llc_im, urc_re, urc_im, smul_eq_mul]

/-- **Edge-split form of the level's explicit formula (swap form on the left).**
`2πi Σ_ρ m_ρ h(ρ) = hEdge(−T) − hEdge(T)
  + i ∫_{−T}^{T} h(b+iy)·[log(√q/2π) + ψ(b+iy) − Σ Λ_a(n)n^{−(b+iy)}] dy
  − i ∫_{−T}^{T} h(a+iy)·(−(Λ_D)'/Λ_D(2−(a+iy))) dy`. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_level_explicit_formula_edges.solution {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I)))) := by
  rw [level_explicit_formula L hab hT (boundary_zero_free L hab (by linarith) hT hhor hleft) hh,
    rectIntegral_Lam_edges]
  have eR : (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) * logDeriv L.Lam ((b : ℂ) + y * I)) =
      ∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
        (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
          - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [logDeriv_Lam_right L (by simpa using hb)]
  have eL : (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) * logDeriv L.Lam ((a : ℂ) + y * I)) =
      ∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
        (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I))) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [logDeriv_Lam_left_swap L]
  rw [eR, eL]

/-! ### 3. The window form of the level at finite height -/

end StripLevel

end CMStrip
end
end RH
