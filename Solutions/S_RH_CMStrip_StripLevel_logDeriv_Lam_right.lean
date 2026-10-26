-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.logDeriv_Lam_right
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_right.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_F_differentiableOn', 'RH_CMStrip_StripLevel_F_eq_LSeries', 'RH_CMStrip_StripLevel_Lam_eq_of_Gamma_ne', 'RH_CMStrip_StripLevel_sqrtScale_ne', 'RH_CMStrip_logDeriv_F_eq_vonMangoldt_levelInv', 'RH_CMWindow_Level_LSeries_ne_zero'].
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
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Definitions.Def_RH_CMStrip_LevelInv
import Theorems.Thm_RH_CMStrip_StripLevel_F_differentiableOn
import Theorems.Thm_RH_CMStrip_StripLevel_F_eq_LSeries
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_eq_of_Gamma_ne
import Theorems.Thm_RH_CMStrip_StripLevel_sqrtScale_ne
import Theorems.Thm_RH_CMStrip_logDeriv_F_eq_vonMangoldt_levelInv
import Theorems.Thm_RH_CMWindow_Level_LSeries_ne_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelExplicitEdges.lean
namespace RH

noncomputable section
open Filter Topology Complex
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### The right edge -/

/-- **Right edge.** For `Re s > 9/2`:
`Λ'/Λ(s) = log(√q/2π) + ψ(s) − Σ_n Λ_a(n) n^{−s}`, with `Λ_a = vonMangoldtOf levelArith levelInv` the level's von
Mangoldt coefficients (`= Λ_η` on the window `n < N`, `logDeriv_F_eq_vonMangoldt_window`), `ψ = logDeriv Γ`, and
`log` the principal branch (of the positive real `√q/2π`, so `= Real.log`). -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_right.solution {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.Lam s =
      Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma s
        - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s := by
  have hs0 : 0 < s.re := by linarith
  set a : ℝ := Real.sqrt L.q / (2 * π) with ha_def
  have hac : (a : ℂ) ≠ 0 := sqrtScale_ne L
  have hc := L.c_ne
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hΓd : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hA0 : (a : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hac
  have hAd : HasDerivAt (fun t : ℂ => (a : ℂ) ^ t) ((a : ℂ) ^ s * Complex.log a) s :=
    by simpa using (hasDerivAt_id s).const_cpow (Or.inl hac)
  have hlA : logDeriv (fun t : ℂ => (a : ℂ) ^ t) s = Complex.log a := by
    rw [logDeriv_apply, hAd.deriv]; field_simp
  have hFd : DifferentiableAt ℂ L.F s :=
    (L.F_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0:ℝ) < s.re from hs0)))
  have hFne : L.F s ≠ 0 := by
    rw [L.F_eq_LSeries (by linarith)]
    exact mul_ne_zero (inv_ne_zero hc) (L.LSeries_ne_zero s (by linarith))
  have hev : L.Lam =ᶠ[𝓝 s]
      fun t => L.c * (((a : ℂ) ^ t * Complex.Gamma t) * L.F t) := by
    have hopen : {t : ℂ | 0 < t.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0
    filter_upwards [hopen] with t ht
    exact Lam_eq_of_Gamma_ne L (Complex.Gamma_ne_zero_of_re_pos ht)
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul s L.c hc]
  rw [logDeriv_mul (f := fun t : ℂ => (a : ℂ) ^ t * Complex.Gamma t) (g := L.F) s
    (mul_ne_zero hA0 hΓ) hFne (hAd.differentiableAt.mul hΓd) hFd,
    logDeriv_mul (f := fun t : ℂ => (a : ℂ) ^ t) (g := Complex.Gamma) s hA0 hΓ
      hAd.differentiableAt hΓd, hlA, logDeriv_F_eq_vonMangoldt_levelInv L hs]
  ring

/-! ### The left edge -/

/-! ### The zeros in a box, and the horizontal edges -/

end StripLevel

end CMStrip
end
end RH
