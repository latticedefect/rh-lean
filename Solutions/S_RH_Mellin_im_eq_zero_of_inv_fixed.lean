-- GENERATED from intake/raw/plans_2026-10-31/six/Mellin.lean@0d333c7 (namespace RH.Mellin) :: RH.Mellin.im_eq_zero_of_inv_fixed
-- (intake copy intake/raw/plans_2026-10-31/six/Mellin.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Mellin = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Mellin_im_eq_zero_of_inv_fixed.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['conj_mellin'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Mellin_inv_eq']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit15.json (gen.py --units unit15).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Mellin_inv_eq
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

/-!
`ι g = u⁻² g(1/u)` is `s ↦ 2 − s` on the Mellin side (`mellin_cpow_smul`, `mellin_comp_inv`, congruence on `Ioi 0`);
for a real `ι`-fixed `g`, `M(s) = M(2 − s) = M(s̄) = conj M(s)` on `Re s = 1`. LSP-checked at the pin, pure trio.
Intake (not built).
-/

open Complex MeasureTheory Set

namespace RH.Mellin

private lemma conj_mellin (g : ℝ → ℝ) (s : ℂ) :
    (starRingEnd ℂ) (mellin (fun u : ℝ => (g u : ℂ)) s) = mellin (fun u : ℝ => (g u : ℂ)) ((starRingEnd ℂ) s) := by
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1
  have hu' : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt hu)]; exact Real.pi_ne_zero.symm
  rw [show (starRingEnd ℂ) s - 1 = (starRingEnd ℂ) (s - 1) by simp, Complex.cpow_conj _ _ hu',
    Complex.conj_ofReal]

theorem _root_.P2MW.S_RH_Mellin_im_eq_zero_of_inv_fixed.solution (g : ℝ → ℝ) (hg : ∀ u : ℝ, 0 < u → u⁻¹ ^ 2 * g u⁻¹ = g u) (t : ℝ) :
    (mellin (fun u : ℝ => (g u : ℂ)) (1 + t * I)).im = 0 := by
  set M := mellin (fun u : ℝ => (g u : ℂ)) (1 + t * I)
  have h1 : M = mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * (g u⁻¹ : ℂ)) (1 + t * I) := by
    unfold M mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only
    congr 1
    rw [← hg u hu]; push_cast; ring
  rw [RH.Mellin.inv_eq (fun u => (g u : ℂ))] at h1
  have h2 : (2 : ℂ) - (1 + t * I) = (starRingEnd ℂ) (1 + t * I) := by
    apply Complex.ext <;> simp; norm_num
  rw [h2, ← conj_mellin] at h1
  have := congrArg Complex.im h1
  rw [Complex.conj_im] at this
  linarith

end RH.Mellin

end
