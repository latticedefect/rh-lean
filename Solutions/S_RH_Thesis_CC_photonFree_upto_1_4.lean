-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.photonFree_upto_1_4
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_photonFree_upto_1_4.solution`;
-- 11 inline helper(s) kept `private` in their source namespaces: ['log_pi_lt', 'archKernel_zero_gt', 'sq_integral_abs_le', 'kappa_le', 'cell_lower', 'tail_lower', 'numeric_cert', 'phis_le', 'abs_cosTransform_le', 'arch_nonneg_Q', 'lt_two_of_log_le'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_archKernel_ge_partial', 'RH_Thesis_CC_archKernel_zero_ge', 'RH_Thesis_CC_cosTransform_Q', 'RH_Thesis_CC_exists_Qpre', 'RH_Thesis_CC_integrable_cosTransform_sq', 'RH_Thesis_CC_integrable_mul_cont', 'RH_Thesis_CC_plancherel_window', 'RH_Thesis_CC_primeComb_eq_zero_of_lt_two', 'RH_Thesis_CC_step_bathtub', 'RH_Thesis_CC_window_hasCompactSupport']; bundles: ['Def_RH_Thesis_CC'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Thesis_CC_archKernel_zero_ge
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_integrable_mul_cont
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_CC_primeComb_eq_zero_of_lt_two
import Theorems.Thm_RH_Thesis_CC_step_bathtub
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.ConjExponents
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Basic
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
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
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

section arch
open RH.Thesis

private theorem log_pi_lt : Real.log Real.pi < 1.1558 := by
  have hlogpi_le : Real.log Real.pi ≤ Real.pi / Real.exp 1 := by
    have hx : (0 : ℝ) < Real.pi / Real.exp 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div Real.pi_ne_zero (Real.exp_ne_zero 1), Real.log_exp] at h1
    linarith
  have hpiU : Real.pi < 3.141593 := Real.pi_lt_d6
  have heL : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hratio : Real.pi / Real.exp 1 < 1.1558 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [hpiU, heL, Real.pi_pos]
  exact lt_of_le_of_lt hlogpi_le hratio

/-- `k(0) > −5.49` (the exact value is `−γ − π/2 − 3 log 2 − log π ≈ −5.3722`). -/
private theorem archKernel_zero_gt : (-5.49 : ℝ) < archKernel 0 := by
  have h := RH.Thesis.CC.archKernel_zero_ge 40 (by norm_num)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ := log_pi_lt
  have hS : (-3.64 : ℝ) ≤ ∑ n ∈ Finset.range 40, t0 n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t0]
    norm_num
  norm_num at h
  linarith

end arch

section qred
open RH.Thesis MeasureTheory Real

variable {g : ℝ → ℝ} {a : ℝ}

section basecase
open RH.Thesis MeasureTheory Real

/-- Cauchy–Schwarz on the support: `(∫|g|)² ≤ log x · ∫ g²`. -/
private lemma sq_integral_abs_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x) :
    (∫ w, |g w|) ^ 2 ≤ Real.log x * ∫ w, g w ^ 2 := by
  set a := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by have := Real.log_pos hx; positivity
  set S := Set.Icc (-a) a
  set h : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hcont : Continuous (fun w => |g w|) := hg.smooth.continuous.abs
  have hcs : HasCompactSupport (fun w => |g w|) := by
    show HasCompactSupport ((fun t : ℝ => |t|) ∘ g)
    exact (RH.Thesis.CC.window_hasCompactSupport hg).comp_left abs_zero
  have hgm : MemLp (fun w => |g w|) (ENNReal.ofReal 2) volume := hcont.memLp_of_hasCompactSupport hcs
  have hhm : MemLp h (ENNReal.ofReal 2) volume :=
    memLp_indicator_const _ measurableSet_Icc (1 : ℝ) (Or.inr (by simp))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun w => abs_nonneg (g w)))
    (Filter.Eventually.of_forall (fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)) hgm hhm
  have e1 : (fun w => |g w| * h w) = fun w => |g w| := by
    funext w
    by_cases hw : w ∈ S
    · simp [h, hw]
    · have : a < |w| := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hw
        rcases hw with h1 | h1
        · linarith [neg_abs_le w]
        · linarith [le_abs_self w]
      simp [h, hw, hg.support w this]
  have e2 : (fun w => |g w| ^ (2 : ℝ)) = fun w => g w ^ 2 := by
    funext w; rw [Real.rpow_two, sq_abs]
  have e3 : ∫ w, h w ^ (2 : ℝ) = Real.log x := by
    have : (fun w => h w ^ (2 : ℝ)) = h := by
      funext w; by_cases hw : w ∈ S <;> simp [h, hw]
    rw [this, integral_indicator_const _ measurableSet_Icc]
    simp
    rw [max_eq_left (by linarith), ha]
    ring
  rw [e1, e2, e3] at hH
  have hG : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hL : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hI : 0 ≤ ∫ w, |g w| := integral_nonneg (fun w => abs_nonneg _)
  calc (∫ w, |g w|) ^ 2 ≤ ((∫ w, g w ^ 2) ^ (1 / (2:ℝ)) * Real.log x ^ (1 / (2:ℝ))) ^ 2 :=
        pow_le_pow_left₀ hI hH 2
    _ = Real.log x * ∫ w, g w ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.log x ^ _), ← Real.rpow_mul hG,
          ← Real.rpow_mul hL]
        norm_num
        ring
end basecase

section nodes
open RH.Thesis

/-- `kappa j ≤ k(j/2)` for `j ≤ 18` (head of the series, 30 terms, plus `k(0) > −5.49`). -/
private theorem kappa_le (j : ℕ) (hj : j ≤ 18) : kappa j ≤ archKernel ((j : ℝ) / 2) := by
  have h0 := archKernel_zero_gt
  have h1 := RH.Thesis.CC.archKernel_ge_partial ((j : ℝ) / 2) 30
  have key : kappa j ≤ -5.49 + ∑ n ∈ Finset.range 30, termK n ((j : ℝ) / 2) := by
    interval_cases j <;>
      (simp only [kappa, Finset.sum_range_succ, Finset.sum_range_zero, termK]; norm_num)
  linarith

/-- `phis j` bounds `(τ² + ¼)² k(τ)` from below on the cell `[j/2, (j+1)/2]`. -/
private theorem cell_lower {j : ℕ} (hj : j ≤ 18) {τ : ℝ} (h1 : (j : ℝ) / 2 ≤ τ) (h2 : τ ≤ ((j : ℝ) + 1) / 2) :
    phis j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have ht : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
  have hk : kappa j ≤ archKernel τ :=
    (kappa_le j hj).trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  unfold phis
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ (((j : ℝ) + 1) / 2) ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ (((j : ℝ) + 1) / 2) ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * kappa j ≤ (τ ^ 2 + 1 / 4) ^ 2 * kappa j := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk (by positivity)
  · have hP : (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : ((j : ℝ) / 2) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : ((j : ℝ) / 2) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk (not_lt.mp hneg) (by positivity)

/-- Beyond `τ = 9` the integrand weight is at least `phis 18`. -/
private theorem tail_lower {τ : ℝ} (h : (9 : ℝ) < τ) : phis 18 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk : kappa 18 ≤ archKernel τ := by
    have := kappa_le 18 le_rfl
    refine this.trans (RH.Thesis.Golden.archKernel_mono (by norm_num) ?_)
    norm_num; linarith
  have hκ : (0 : ℝ) ≤ kappa 18 := by simp only [kappa]; norm_num
  have hP : (((18 : ℕ) : ℝ) / 2) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by
    have : (((18 : ℕ) : ℝ) / 2) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2
    linarith
  have hneg : ¬ kappa 18 < 0 := not_lt.mpr hκ
  unfold phis
  rw [if_neg hneg]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) hk hκ (by positivity)

/-- The numerical certificate: `phis 18 · π ≥ 0.337 · ½ · Σ_{j<18} (phis 18 − phis j)` with `π ≥ 3.14`. -/
private theorem numeric_cert : (0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j) ≤ phis 18 * 3.14 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phis, kappa]
  norm_num

private theorem phis_le : ∀ j < 18, phis j ≤ phis 18 := by
  intro j hj
  interval_cases j <;> (simp only [phis, kappa]; norm_num)

end nodes

section main
open RH.Thesis MeasureTheory Real Set

private lemma abs_cosTransform_le {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w, |h w| := by
  have hI : Integrable (fun w => h w * Real.cos (τ * w)) :=
    RH.Thesis.CC.integrable_mul_cont hh (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have hhI : Integrable h := hh.smooth.continuous.integrable_of_hasCompactSupport (RH.Thesis.CC.window_hasCompactSupport hh)
  calc |cosTransform h τ| = |∫ w, h w * Real.cos (τ * w)| := rfl
    _ ≤ ∫ w, |h w * Real.cos (τ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |h w| := by
        apply integral_mono hI.abs hhI.abs
        intro w
        simp only
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **The Fourier-side bathtub**: for a window `h` at level `log x ≤ 0.337`,
`∫₀^∞ ((τ²+¼) ĥ(τ))² k(τ) dτ ≥ 0`. -/
private theorem arch_nonneg_Q {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hx : 1 < x) (hlog : Real.log x ≤ 0.337) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  set M := ∫ w, h w ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg (fun w => sq_nonneg _)
  have hsq := RH.Thesis.CC.integrable_cosTransform_sq hh
  have heE : ∀ τ, cosTransform h τ ^ 2 ≤ 0.337 * M := by
    intro τ
    have h1 := abs_cosTransform_le hh τ
    have h2 := sq_integral_abs_le hh hx
    have h3 : 0 ≤ ∫ w, |h w| := integral_nonneg (fun w => abs_nonneg _)
    calc cosTransform h τ ^ 2 = |cosTransform h τ| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ w, |h w|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ Real.log x * M := h2
      _ ≤ 0.337 * M := mul_le_mul_of_nonneg_right hlog hM0
  have hbath := RH.Thesis.CC.step_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (E := 0.337 * M) (δ := 1 / 2) (by norm_num) 18 phis
    (fun τ => sq_nonneg _) heE hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (by
      intro j hj τ hτ
      apply cell_lower (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail_lower
      push_cast at hτ; linarith)
    phis_le
  rw [RH.Thesis.CC.plancherel_window hh] at hbath
  have hcert := numeric_cert
  have hφ18 : 0 ≤ phis 18 := by simp only [phis, kappa]; norm_num
  have hπ : (3.14 : ℝ) ≤ π := Real.pi_gt_d2.le
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hbath
  have : 0.337 * M * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j)
      = M * ((0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j)) := by ring
  rw [this]
  have h4 : M * ((0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j)) ≤ M * (phis 18 * 3.14) :=
    mul_le_mul_of_nonneg_left hcert hM0
  nlinarith [mul_le_mul_of_nonneg_left hπ (mul_nonneg hφ18 hM0)]

end main

section final
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

private lemma lt_two_of_log_le {x : ℝ} (hx : 1 < x) (hlog : Real.log x ≤ 0.337) : x < 2 := by
  have h1 : x ≤ Real.exp (1 / 2) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; linarith
  have h2 : Real.exp (1 / 2) < 2 := by
    have := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- **Photon-free positivity at every level `1 < x` with `log x ≤ 0.337` (so `x ≤ 1.4`).**
No `ĝ(0) = 0` hypothesis, no prolate/Sonin input: `g = Q h`, then the Fourier-side bathtub. -/
theorem _root_.P2MW.S_RH_Thesis_CC_photonFree_upto_1_4.solution {x : ℝ} (hx : 1 < x) (hlog : Real.log x ≤ 0.337) {g : ℝ → ℝ}
    (hg : IsWindow x g) (hM : poleMoment g = 0) : 0 ≤ weilForm x g := by
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q hh hx hlog
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  unfold weilForm
  rw [hM, RH.Thesis.CC.primeComb_eq_zero_of_lt_two hx (lt_two_of_log_le hx hlog), e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end final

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
