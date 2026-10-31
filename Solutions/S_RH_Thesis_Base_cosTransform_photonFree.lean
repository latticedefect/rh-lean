-- GENERATED from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.cosTransform_photonFree
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.BaseCase = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Base_cosTransform_photonFree.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['poleMoment_eq_cosh'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Base_integrable_mul_cont']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Base_integrable_mul_cont
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Regular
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
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Continuous
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.Defs

section

/-!

Photon-free positivity holds at every level `1 < x ≤ x₀` for some `x₀ > 1` (`photonFree_base`).
Route: Plancherel in the window normalisation `∫₀^∞ ĝ² = π ∫ g²` (`plancherel_window`, from Mathlib's
`HasCompactSupport.toSchwartzMap` + `SchwartzMap.integral_norm_sq_fourier`); the photon-free squeeze
`ĝ(τ) = ∫ g (cos τw − cosh(w/2))` (`cosTransform_photonFree`) with `|cos τw − cosh(w/2)| ≤ (T²/2 + ¼) a²`
(`cos_sub_cosh_le`) and Cauchy–Schwarz `(∫|g|)² ≤ log x ∫ g²` (`sq_integral_abs_le`) make the low band `[0, T]`
carry `O(a⁵)` of the mass; `k` is increasing (`archKernel_mono`, sealed) and `k(T) > 0` for some `T`
(`exists_archKernel_pos`, from the sealed `sharp_digamma_strip`); below `x = 2` the prime comb is empty.
Intake (not built).
-/

open RH.Thesis MeasureTheory Real

namespace RH.Thesis.Base

private lemma poleMoment_eq_cosh {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    poleMoment g = ∫ w, g w * Real.cosh (w / 2) := by
  have h1 : poleMoment g = ∫ w, g w * Real.exp (w / 2) := by
    unfold poleMoment
    rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even]; congr 1; congr 1; ring
  have hA := RH.Thesis.Base.integrable_mul_cont hg (f := fun w => Real.exp (-w / 2)) (by fun_prop)
  have hB := RH.Thesis.Base.integrable_mul_cont hg (f := fun w => Real.exp (w / 2)) (by fun_prop)
  have : 2 * poleMoment g = ∫ w, g w * (2 * Real.cosh (w / 2)) := by
    have e : 2 * poleMoment g = (∫ w, g w * Real.exp (-w / 2)) + ∫ w, g w * Real.exp (w / 2) := by
      rw [two_mul]; nth_rewrite 2 [h1]; rfl
    rw [e, ← integral_add hA hB]
    congr 1; funext w
    rw [Real.cosh_eq]; ring_nf
  have e2 : ∫ w, g w * (2 * Real.cosh (w / 2)) = 2 * ∫ w, g w * Real.cosh (w / 2) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  linarith

theorem _root_.P2MW.S_RH_Thesis_Base_cosTransform_photonFree.solution {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) (τ : ℝ) :
    cosTransform g τ = ∫ w, g w * (Real.cos (τ * w) - Real.cosh (w / 2)) := by
  have hc := RH.Thesis.Base.integrable_mul_cont hg (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have hh := RH.Thesis.Base.integrable_mul_cont hg (f := fun w => Real.cosh (w / 2)) (by fun_prop)
  have : ∫ w, g w * (Real.cos (τ * w) - Real.cosh (w / 2))
      = (∫ w, g w * Real.cos (τ * w)) - ∫ w, g w * Real.cosh (w / 2) := by
    rw [← integral_sub hc hh]; congr 1; funext w; ring
  rw [this, ← poleMoment_eq_cosh hg, hM, sub_zero]
  rfl

end RH.Thesis.Base

end
