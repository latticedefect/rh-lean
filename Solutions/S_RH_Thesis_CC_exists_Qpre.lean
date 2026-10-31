-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.exists_Qpre
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_exists_Qpre.solution`;
-- 15 inline helper(s) kept `private` in their source namespaces: ['hasDerivAt_Aint', 'hasDerivAt_Bint', 'hasDerivAt_hsol', 'hasDerivAt_d1', 'contDiff_of_hasDerivAt', 'contDiff_Aint', 'contDiff_Bint', 'contDiff_hsol', 'intervalIntegral_zero_of_Ioo', 'integral_interval_eq_full', 'window_zero_of_le', 'full_A', 'full_B', 'hsol_support', 'hsol_even'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_CC'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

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

private lemma hasDerivAt_Aint (hg : Continuous g) (w : ℝ) :
    HasDerivAt (Aint g a) (Real.exp (w / 2) * g w) w := by
  unfold Aint
  have hc : Continuous (fun s => Real.exp (s / 2) * g s) := by fun_prop
  exact hc.integral_hasStrictDerivAt (-a) w |>.hasDerivAt

private lemma hasDerivAt_Bint (hg : Continuous g) (w : ℝ) :
    HasDerivAt (Bint g a) (-(Real.exp (-w / 2) * g w)) w := by
  have hc : Continuous (fun s => Real.exp (-s / 2) * g s) := by fun_prop
  have h := (hc.integral_hasStrictDerivAt a w).hasDerivAt.neg
  have e : Bint g a = fun w => -∫ s in a..w, Real.exp (-s / 2) * g s := by
    funext w; unfold Bint; rw [intervalIntegral.integral_symm]
  rw [e]; exact h

private lemma hasDerivAt_hsol (hg : Continuous g) (w : ℝ) :
    HasDerivAt (hsol g a) ((1 / 2) * (Real.exp (w / 2) * Bint g a w - Real.exp (-w / 2) * Aint g a w)) w := by
  have h1 : HasDerivAt (fun w => Real.exp (-w / 2)) (Real.exp (-w / 2) * (-1 / 2)) w := by
    have := (((hasDerivAt_id w).neg).div_const 2).exp
    simpa using this
  have h2 : HasDerivAt (fun w => Real.exp (w / 2)) (Real.exp (w / 2) * (1 / 2)) w := by
    have := (((hasDerivAt_id w)).div_const 2).exp
    simpa using this
  have := (h1.mul (hasDerivAt_Aint (a := a) hg w)).add (h2.mul (hasDerivAt_Bint (a := a) hg w))
  have e1 : Real.exp (-w / 2) * Real.exp (w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e2 : Real.exp (w / 2) * Real.exp (-w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  refine (this.congr_deriv ?_)
  linear_combination (g w) * e1 - (g w) * e2

private lemma hasDerivAt_d1 (hg : Continuous g) (w : ℝ) :
    HasDerivAt (fun w => (1 / 2) * (Real.exp (w / 2) * Bint g a w - Real.exp (-w / 2) * Aint g a w))
      (hsol g a w / 4 - g w) w := by
  have h1 : HasDerivAt (fun w => Real.exp (-w / 2)) (Real.exp (-w / 2) * (-1 / 2)) w := by
    have := (((hasDerivAt_id w).neg).div_const 2).exp
    simpa using this
  have h2 : HasDerivAt (fun w => Real.exp (w / 2)) (Real.exp (w / 2) * (1 / 2)) w := by
    have := (((hasDerivAt_id w)).div_const 2).exp
    simpa using this
  have := ((h2.mul (hasDerivAt_Bint (a := a) hg w)).sub (h1.mul (hasDerivAt_Aint (a := a) hg w))).const_mul (1 / 2 : ℝ)
  have e1 : Real.exp (-w / 2) * Real.exp (w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e2 : Real.exp (w / 2) * Real.exp (-w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  refine (this.congr_deriv ?_)
  unfold hsol
  linear_combination (-(g w) / 2) * e1 + (-(g w) / 2) * e2

private lemma contDiff_of_hasDerivAt {f F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hd : ∀ w, HasDerivAt f (F w) w) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun w => (hd w).differentiableAt, ?_⟩
  have : deriv f = F := funext fun w => (hd w).deriv
  rw [this]; exact hF

private lemma contDiff_Aint (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (Aint g a) :=
  contDiff_of_hasDerivAt (F := fun w => Real.exp (w / 2) * g w)
    (ContDiff.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2)) hg)
    (hasDerivAt_Aint hg.continuous)

private lemma contDiff_Bint (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (Bint g a) :=
  contDiff_of_hasDerivAt (F := fun w => -(Real.exp (-w / 2) * g w))
    (ContDiff.neg (ContDiff.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)) hg))
    (hasDerivAt_Bint hg.continuous)

private lemma contDiff_hsol (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (hsol g a) := by
  unfold hsol
  exact ContDiff.add
    (ContDiff.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)) (contDiff_Aint hg))
    (ContDiff.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2)) (contDiff_Bint hg))

private lemma intervalIntegral_zero_of_Ioo {F : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hF : ∀ s ∈ Set.Ioo u v, F s = 0) : ∫ s in u..v, F s = 0 := by
  rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hF

private lemma integral_interval_eq_full {F : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hF : ∀ s, a ≤ |s| → F s = 0) :
    ∫ s in (-a)..a, F s = ∫ s, F s := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply hF
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hs
  rcases hs with h | h
  · linarith [neg_abs_le s]
  · linarith [le_abs_self s]

section window
variable {x : ℝ}

private lemma window_zero_of_le (hx : 1 < x) (hg : IsWindow x g) {s : ℝ} (hs : Real.log x / 2 ≤ |s|) : g s = 0 := by
  set a := Real.log x / 2 with ha
  have hcl : IsClosed {w | g w = 0} := isClosed_eq hg.smooth.continuous continuous_const
  have hsub : Set.Ioi a ⊆ {w | g w = 0} := fun w hw => by
    apply hg.support
    have : a < w := hw
    rw [abs_of_pos (by have := Real.log_pos hx; linarith)]; exact this
  have hcl' := closure_minimal hsub hcl
  rw [closure_Ioi] at hcl'
  have hga : g a = 0 := hcl' (Set.mem_Ici.mpr le_rfl)
  rcases lt_or_eq_of_le hs with h | h
  · exact hg.support s h
  · rcases abs_choice s with e | e
    · rw [e] at h; rw [← h]; exact hga
    · rw [e] at h
      have : s = -a := by linarith
      rw [this, hg.even]; exact hga

private lemma full_A (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∫ s in (-(Real.log x / 2))..(Real.log x / 2), Real.exp (s / 2) * g s = 0 := by
  have ha : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; positivity
  rw [integral_interval_eq_full ha (fun s hs => by rw [window_zero_of_le hx hg hs]; simp)]
  have h1 : poleMoment g = ∫ w, g w * Real.exp (w / 2) := by
    unfold poleMoment
    rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even]; congr 1; congr 1; ring
  rw [hM] at h1
  rw [h1]; congr 1; funext w; ring

private lemma full_B (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∫ s in (-(Real.log x / 2))..(Real.log x / 2), Real.exp (-s / 2) * g s = 0 := by
  have ha : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; positivity
  rw [integral_interval_eq_full ha (fun s hs => by rw [window_zero_of_le hx hg hs]; simp)]
  have : (fun s => Real.exp (-s / 2) * g s) = fun s => g s * Real.exp (-s / 2) := by
    funext s; ring
  rw [this]; exact hM

private lemma hsol_support (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) (w : ℝ)
    (hw : Real.log x / 2 < |w|) : hsol g (Real.log x / 2) w = 0 := by
  set a := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by have := Real.log_pos hx; positivity
  have hAz : ∀ s, a < |s| → Real.exp (s / 2) * g s = 0 := fun s hs => by rw [hg.support s hs]; simp
  have hBz : ∀ s, a < |s| → Real.exp (-s / 2) * g s = 0 := fun s hs => by rw [hg.support s hs]; simp
  have hfA := full_A hx hg hM
  have hfB := full_B hx hg hM
  have hAint : IntervalIntegrable (fun s => Real.exp (s / 2) * g s) volume (-a) a := by
    apply Continuous.intervalIntegrable; have := hg.smooth.continuous; fun_prop
  have hBint : IntervalIntegrable (fun s => Real.exp (-s / 2) * g s) volume (-a) a := by
    apply Continuous.intervalIntegrable; have := hg.smooth.continuous; fun_prop
  rcases lt_abs.mp hw with hw | hw
  · -- w > a
    have hA : Aint g a w = 0 := by
      unfold Aint
      have hc : Continuous (fun s => Real.exp (s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) a) (hc.intervalIntegrable a w), hfA, zero_add]
      apply intervalIntegral_zero_of_Ioo hw.le
      intro s hs; apply hAz; rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
    have hB : Bint g a w = 0 := by
      unfold Bint
      have hc : Continuous (fun s => Real.exp (-s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
      rw [intervalIntegral.integral_symm, intervalIntegral_zero_of_Ioo hw.le, neg_zero]
      intro s hs; apply hBz; rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
    unfold hsol; rw [hA, hB]; simp
  · -- w < -a
    have hc1 : Continuous (fun s => Real.exp (s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
    have hc2 : Continuous (fun s => Real.exp (-s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
    have hA : Aint g a w = 0 := by
      unfold Aint
      rw [intervalIntegral.integral_symm, intervalIntegral_zero_of_Ioo (by linarith), neg_zero]
      intro s hs; apply hAz; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
    have hB : Bint g a w = 0 := by
      unfold Bint
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable w (-a)) (hc2.intervalIntegrable (-a) a), hfB, add_zero]
      apply intervalIntegral_zero_of_Ioo (by linarith)
      intro s hs; apply hBz; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
    unfold hsol; rw [hA, hB]; simp

private lemma hsol_even (hg : IsWindow x g) (a w : ℝ) : hsol g a (-w) = hsol g a w := by
  have hA : Aint g a (-w) = Bint g a w := by
    unfold Aint Bint
    have := intervalIntegral.integral_comp_neg (a := w) (b := a) (fun s => Real.exp (s / 2) * g s)
    simp only [hg.even] at this
    rw [← this]
  have hB : Bint g a (-w) = Aint g a w := by
    unfold Aint Bint
    have := intervalIntegral.integral_comp_neg (a := -a) (b := w) (fun s => Real.exp (-s / 2) * g s)
    simp only [hg.even] at this
    simp only [neg_neg] at this
    exact this.symm
  unfold hsol
  rw [hA, hB]
  have e : -(-w) / 2 = w / 2 := by ring
  have e' : -w / 2 = -w / 2 := rfl
  rw [e]; ring_nf

end window

/-- **Every photon-free window is `Q h` for a window `h` of the same level**:
`g = h/4 − h''` with `IsWindow x h` (CC §3 Lemma 3 in our coordinates; `Q = −d²/dw² + ¼`). -/
theorem _root_.P2MW.S_RH_Thesis_CC_exists_Qpre.solution {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∃ h : ℝ → ℝ, IsWindow x h ∧ ∀ w, g w = h w / 4 - deriv (deriv h) w := by
  refine ⟨hsol g (Real.log x / 2), ⟨contDiff_hsol hg.smooth, hsol_even hg _, hsol_support hx hg hM⟩, ?_⟩
  intro w
  have hd : deriv (hsol g (Real.log x / 2)) = fun w => (1 / 2) * (Real.exp (w / 2) * Bint g (Real.log x / 2) w
      - Real.exp (-w / 2) * Aint g (Real.log x / 2) w) :=
    funext fun w => (hasDerivAt_hsol hg.smooth.continuous w).deriv
  rw [hd, (hasDerivAt_d1 hg.smooth.continuous w).deriv]
  ring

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
