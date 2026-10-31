-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.cosTransform_Q
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_cosTransform_Q.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['ibp_cos', 'ibp_sin'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_deriv_contDiff']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_deriv_contDiff
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Defs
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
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
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

/-!

Consolidated scratch file (series for `archKernel`, step-function bathtub, the `Q = -d^2/dw^2 + 1/4` reduction, and a Plancherel excerpt
from `base/BaseCase.lean`).  Not built; not in the repository's lake roots; checked with the lean-lsp tools only.

Main results (standard kernel foundations only: propext, Classical.choice, Quot.sound):
* `exists_Qpre`          photon-free window `g` = `h/4 - h''` for a window `h` of the same level (CC section 3, Lemma 3, in our coordinates)
* `poleMoment_Q`         conversely `Q h` is photon-free
* `cosTransform_Q`       `ĝ = (τ² + 1/4) ĥ`
* `archKernel_zero_gt`, `archKernel_ge_partial`   certified lower bounds for `k`
* `step_bathtub`         the abstract bathtub inequality
* `photonFree_le_seven_fifths`   photon-free positivity at every level `1 < x ≤ 7/5` (no `ĝ(0) = 0` needed)
-/

namespace RH.Thesis.CC

section qred
open RH.Thesis MeasureTheory Real

variable {g : ℝ → ℝ} {a : ℝ}

section ibp

private lemma ibp_cos {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) (τ : ℝ) :
    ∫ w, deriv u w * Real.cos (τ * w) = τ * ∫ w, u w * Real.sin (τ * w) := by
  have hu' := RH.Thesis.CC.deriv_contDiff hu
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt
  have hv : ∀ x, HasDerivAt (fun w => Real.cos (τ * w)) (-(τ * Real.sin (τ * x))) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul τ).cos
    simpa [mul_comm] using this
  have hI1 : Integrable (u * fun w => -(τ * Real.sin (τ * w))) := by
    have : Continuous (u * fun w => -(τ * Real.sin (τ * w))) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have hI2 : Integrable (deriv u * fun w => Real.cos (τ * w)) := by
    have : Continuous (deriv u * fun w => Real.cos (τ * w)) := hu'.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport ((hc.deriv).mul_right)
  have hI3 : Integrable (u * fun w => Real.cos (τ * w)) := by
    have : Continuous (u * fun w => Real.cos (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := fun w => Real.cos (τ * w))
    (u' := deriv u) (v' := fun w => -(τ * Real.sin (τ * w))) (fun x _ => hd x) (fun x _ => hv x) hI1 hI2 hI3
  have h2 : ∫ w, u w * -(τ * Real.sin (τ * w)) = -(τ * ∫ w, u w * Real.sin (τ * w)) := by
    rw [← integral_const_mul, ← integral_neg]; congr 1; funext w; ring
  rw [h2] at this
  linarith

private lemma ibp_sin {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) (τ : ℝ) :
    ∫ w, deriv u w * Real.sin (τ * w) = -(τ * ∫ w, u w * Real.cos (τ * w)) := by
  have hu' := RH.Thesis.CC.deriv_contDiff hu
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt
  have hv : ∀ x, HasDerivAt (fun w => Real.sin (τ * w)) (τ * Real.cos (τ * x)) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul τ).sin
    simpa [mul_comm] using this
  have hI1 : Integrable (u * fun w => τ * Real.cos (τ * w)) := by
    have : Continuous (u * fun w => τ * Real.cos (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have hI2 : Integrable (deriv u * fun w => Real.sin (τ * w)) := by
    have : Continuous (deriv u * fun w => Real.sin (τ * w)) := hu'.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport ((hc.deriv).mul_right)
  have hI3 : Integrable (u * fun w => Real.sin (τ * w)) := by
    have : Continuous (u * fun w => Real.sin (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := fun w => Real.sin (τ * w))
    (u' := deriv u) (v' := fun w => τ * Real.cos (τ * w)) (fun x _ => hd x) (fun x _ => hv x) hI1 hI2 hI3
  have h2 : ∫ w, u w * (τ * Real.cos (τ * w)) = τ * ∫ w, u w * Real.cos (τ * w) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  rw [h2] at this
  linarith

/-- **`ĝ = (τ² + ¼) ĥ` for `g = h/4 − h''`.** -/
theorem _root_.P2MW.S_RH_Thesis_CC_cosTransform_Q.solution {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (τ : ℝ) :
    cosTransform (fun w => h w / 4 - deriv (deriv h) w) τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
  have hh' := RH.Thesis.CC.deriv_contDiff hh
  have hc' : HasCompactSupport (deriv h) := hc.deriv
  have e1 := ibp_cos hh' hc' τ
  have e2 := ibp_sin hh hc τ
  unfold cosTransform
  have i1 : Integrable (fun w => h w * Real.cos (τ * w)) :=
    (hh.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hc.mul_right)
  have hc'' : HasCompactSupport (deriv (deriv h)) := hc'.deriv
  have i2 : Integrable (fun w => deriv (deriv h) w * Real.cos (τ * w)) :=
    ((RH.Thesis.CC.deriv_contDiff hh').continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hc''.mul_right)
  have : (fun w => (h w / 4 - deriv (deriv h) w) * Real.cos (τ * w))
      = fun w => (1 / 4) * (h w * Real.cos (τ * w)) - deriv (deriv h) w * Real.cos (τ * w) := by
    funext w; ring
  rw [this, integral_sub (i1.const_mul _) i2, integral_const_mul, e1, e2]
  ring

end ibp

end qred

end RH.Thesis.CC

/-! # Hilbert–Schmidt band bounds (new) -/

namespace RH.Thesis.CC.Band
open MeasureTheory Set Real

/-! ## Level `17/10`: nodes at `j/2`, `j ≤ 24` -/

section level17
open RH.Thesis

/-! ### Lower bounds for `k(j/2)`, `j ≤ 24`, by kernel computation over `ℚ` -/

end level17

end RH.Thesis.CC.Band

end
