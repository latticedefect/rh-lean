-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 406163015 :: BrandtBridge.Theta.ThetaAux.completed_differentiable
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['completed_eq_mellin'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Theta_ThetaAux_completed_differentiable.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Theta_ThetaAux_mellin_indicator_Ioi_one', 'RH_Theta_ThetaAux_rate_pos', 'RH_Theta_ThetaAux_tail_mellin', 'RH_Theta_ThetaAux_theta_bound', 'RH_Theta_ThetaAux_theta_continuousOn'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Theta
import Theorems.Thm_RH_Theta_ThetaAux_mellin_indicator_Ioi_one
import Theorems.Thm_RH_Theta_ThetaAux_rate_pos
import Theorems.Thm_RH_Theta_ThetaAux_tail_mellin
import Theorems.Thm_RH_Theta_ThetaAux_theta_bound
import Theorems.Thm_RH_Theta_ThetaAux_theta_continuousOn
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from Theta.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Theta

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

namespace ThetaAux

open Set

private lemma completed_eq_mellin {S D : ℕ → ℂ} {q : ℝ} (s : ℂ) :
    completed S D q s =
      mellin (indicator (Ioi 1) (theta S q)) s - mellin (indicator (Ioi 1) (theta D q)) (2 - s) := by
  unfold completed
  rw [mellin_indicator_Ioi_one, mellin_indicator_Ioi_one]
  have h : (2 : ℂ) - s - 1 = 1 - s := by ring
  rw [h]
  simp_rw [mul_comm (theta _ _ _)]

/-- `completed` is entire. -/
lemma _root_.P2MW.S_RH_Theta_ThetaAux_completed_differentiable.solution {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    Differentiable ℂ (completed S D q) := by
  have h1 := (tail_mellin (rate_pos hq) (theta_continuousOn hS hq)
    (fun t ht => theta_bound hS hq ht)).2
  have h2 := (tail_mellin (rate_pos hq) (theta_continuousOn hD hq)
    (fun t ht => theta_bound hD hq ht)).2
  have : completed S D q = fun s => mellin (indicator (Ioi 1) (theta S q)) s -
      mellin (indicator (Ioi 1) (theta D q)) (2 - s) := funext fun s => completed_eq_mellin s
  rw [this]
  intro s
  exact (h1 s).sub ((h2 (2 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id))

end ThetaAux

end Theta

end

end RH
