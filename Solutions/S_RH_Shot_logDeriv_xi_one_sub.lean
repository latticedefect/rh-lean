-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §13 D_right.lean :: RH.ShotScratch.logDeriv_xi_one_sub
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S13_D_right.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S13_D_right = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_logDeriv_xi_one_sub.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['xi_differentiable', 'xi_one_sub'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Shot_Xi
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

open Complex RH.ArgumentPrinciple ComplexConjugate

namespace RH.Shot
open RH.Shot

private lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

/-- **Left-edge reflection**: `ξ'/ξ(1 − s) = −ξ'/ξ(s)` (from `ξ(1 − s) = ξ(s)`). -/
theorem _root_.P2MW.S_RH_Shot_logDeriv_xi_one_sub.solution (s : ℂ) : logDeriv xi (1 - s) = - logDeriv xi s := by
  have hfun : (fun u => xi (1 - u)) = xi := funext xi_one_sub
  have hd : deriv (fun u => xi (1 - u)) s = - deriv xi (1 - s) := by
    have := ((xi_differentiable (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1))
    have h2 : HasDerivAt (fun u => xi (1 - u)) (deriv xi (1 - s) * -1) s := this
    rw [h2.deriv]; ring
  rw [hfun] at hd
  simp only [logDeriv_apply, xi_one_sub]
  rw [hd, neg_div, neg_neg]

end RH.Shot

end
