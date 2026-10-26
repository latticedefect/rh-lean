-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.logDeriv_Lam_left_swap
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_left_swap.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_completed_swap', 'RH_CMWindow_Level_norm_coeff_le', 'RH_Theta_ThetaAux_completed_differentiable'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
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
import Theorems.Thm_RH_CMStrip_completed_swap
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Theorems.Thm_RH_Theta_ThetaAux_completed_differentiable
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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

/-! ### The left edge -/

private theorem logDeriv_neg (f : ℂ → ℂ) : logDeriv (fun x => -f x) = logDeriv f := by
  funext x; simp [logDeriv_apply, neg_div_neg_eq]

/-- **Left edge, swap form.** `Λ'/Λ(s) = −(Λ_D)'/Λ_D(2−s)` for every `s` (`Λ_D = completed D coeff q`), by
`completed_swap` and the chain rule. No Gamma hypotheses are needed: both sides are `0` at a zero by the Lean
convention `logDeriv = deriv / f`. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_left_swap.solution (s : ℂ) :
    logDeriv L.Lam s = -logDeriv (completed L.D L.coeff L.q) (2 - s) := by
  have hD : Differentiable ℂ (completed L.D L.coeff L.q) :=
    ThetaAux.completed_differentiable L.q_pos L.dual_bound L.norm_coeff_le
  have h2s : DifferentiableAt ℂ (fun t : ℂ => 2 - t) s := by fun_prop
  have hfun : L.Lam = fun t => -(completed L.D L.coeff L.q (2 - t)) := funext fun t => completed_swap L t
  rw [hfun, logDeriv_neg]
  show logDeriv (completed L.D L.coeff L.q ∘ HSub.hSub 2) s = _
  rw [logDeriv_comp (f := completed L.D L.coeff L.q) (hD (2 - s)) h2s]
  have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
  rw [this]; ring

/-! ### The zeros in a box, and the horizontal edges -/

end StripLevel

end CMStrip
end
end RH
