-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.StripTarget.L_differentiableOn
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripTarget_L_differentiableOn.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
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

/-- The target's `L` is analytic on `Re s > 0` (`Λ` is entire for a strong pair; `π^s/Γ` is entire). -/
theorem _root_.P2MW.S_RH_CMStrip_StripTarget_L_differentiableOn.solution (T : StripTarget) : DifferentiableOn ℂ T.L {s : ℂ | 0 < s.re} := by
  have hg : Differentiable ℂ (fun s : ℂ => (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ * T.pair.Λ s / 6) := by
    intro s
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ) ^ z) s :=
      (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) s
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) s := by
      have := Complex.differentiable_one_div_Gamma s
      simpa only [one_div] using this
    have h3 : DifferentiableAt ℂ T.pair.Λ s :=
      T.pair.differentiableAt_Λ (Or.inr T.strong.hf₀) (Or.inr T.strong.hg₀)
    exact ((h1.mul h2).mul h3).div_const _
  exact hg.differentiableOn.congr (fun s hs => T.L_eq s hs)

open Theta

end CMStrip

end

end RH
