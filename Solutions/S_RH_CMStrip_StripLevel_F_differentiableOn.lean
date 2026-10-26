-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.StripLevel.F_differentiableOn
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_F_differentiableOn.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMWindow_Level_norm_coeff_le', 'RH_Theta_ThetaAux_completed_differentiable'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit2.json (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Theorems.Thm_RH_Theta_ThetaAux_completed_differentiable
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from StripLevel.lean
namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMStrip
open CMWindow

open Theta

namespace StripLevel

variable {T : StripTarget} (L : StripLevel T)

/-- The continued evolution is analytic on `Re s > 0`. `completed` is entire, since
`θ_S, θ_D` decay like `e^{−2πt/√q}` on `[1, ∞)`, and `Γ ≠ 0` there. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_F_differentiableOn.solution : DifferentiableOn ℂ L.F {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by
    have : 0 < Real.sqrt L.q / (2 * π) := by
      have := Real.sqrt_pos.mpr L.q_pos
      positivity
    exact_mod_cast this.ne'
  have hcomp : DifferentiableAt ℂ (completed L.coeff L.D L.q) s :=
    ThetaAux.completed_differentiable L.q_pos L.norm_coeff_le L.dual_bound s
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ => (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ z) s :=
    (differentiableAt_id).const_cpow (Or.inl hA)
  have hgam : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hne : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s * Complex.Gamma s ≠ 0 :=
    mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs')).mpr hA)
      (Complex.Gamma_ne_zero_of_re_pos hs')
  unfold StripLevel.F
  exact ((hcomp.div (hpow.mul hgam) hne).div_const _).differentiableWithinAt

end StripLevel

end CMStrip

end

end RH
