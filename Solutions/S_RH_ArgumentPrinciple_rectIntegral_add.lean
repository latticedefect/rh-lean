-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_add
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ii_bot', 'ii_left', 'ii_right', 'ii_top'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_add.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ArgumentPrinciple_bot_mem_bdry', 'RH_ArgumentPrinciple_left_mem_bdry', 'RH_ArgumentPrinciple_right_mem_bdry', 'RH_ArgumentPrinciple_top_mem_bdry'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_bot_mem_bdry
import Theorems.Thm_RH_ArgumentPrinciple_left_mem_bdry
import Theorems.Thm_RH_ArgumentPrinciple_right_mem_bdry
import Theorems.Thm_RH_ArgumentPrinciple_top_mem_bdry
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from ArgumentPrinciple.lean
open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.ArgumentPrinciple

/-! ### Linearity and congruence of the boundary integral -/

section linear

variable {z w : ℂ}

private lemma ii_bot {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re :=
  (hf.comp (by fun_prop : Continuous fun x : ℝ => (x + z.im * I : ℂ)).continuousOn
    (fun _ hx => bot_mem_bdry hx)).intervalIntegrable

private lemma ii_top {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re :=
  (hf.comp (by fun_prop : Continuous fun x : ℝ => (x + w.im * I : ℂ)).continuousOn
    (fun _ hx => top_mem_bdry hx)).intervalIntegrable

private lemma ii_right {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun y : ℝ => f (re w + y * I)) volume z.im w.im :=
  (hf.comp (by fun_prop : Continuous fun y : ℝ => (re w + y * I : ℂ)).continuousOn
    (fun _ hy => right_mem_bdry hy)).intervalIntegrable

private lemma ii_left {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun y : ℝ => f (re z + y * I)) volume z.im w.im :=
  (hf.comp (by fun_prop : Continuous fun y : ℝ => (re z + y * I : ℂ)).continuousOn
    (fun _ hy => left_mem_bdry hy)).intervalIntegrable

lemma _root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_add.solution {f g : ℂ → ℂ} (hf : ContinuousOn f (bdry z w))
    (hg : ContinuousOn g (bdry z w)) :
    rectIntegral (fun s => f s + g s) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_add (ii_bot hf) (ii_bot hg), integral_add (ii_top hf) (ii_top hg),
    integral_add (ii_right hf) (ii_right hg), integral_add (ii_left hf) (ii_left hg)]
  simp only [smul_eq_mul]; ring

end linear

/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-! ### Item 1: one simple pole -/

/-! ### Item 4: the argument principle, given a factorisation -/

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
