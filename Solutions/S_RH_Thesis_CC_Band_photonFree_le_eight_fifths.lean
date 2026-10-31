-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.Band.photonFree_le_eight_fifths
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Band_photonFree_le_eight_fifths.solution`;
-- 8 inline helper(s) kept `private` in their source namespaces: ['kappa2_le', 'cell_lower2', 'tail_lower2', 'log_eight_fifths_le', 'band_gen', 'band8', 'numeric_cert8', 'arch_nonneg_Q_8'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Band_band_core', 'RH_Thesis_CC_Band_cast_LamQ', 'RH_Thesis_CC_archKernel_ge_partial', 'RH_Thesis_CC_archKernel_zero_gt2', 'RH_Thesis_CC_cosTransform_Q', 'RH_Thesis_CC_cumulative_bathtub', 'RH_Thesis_CC_exists_Qpre', 'RH_Thesis_CC_integrable_cosTransform_sq', 'RH_Thesis_CC_plancherel_window', 'RH_Thesis_CC_primeComb_eq_zero_of_lt_two', 'RH_Thesis_CC_window_hasCompactSupport']; bundles: ['Def_RH_Thesis_CC', 'Def_RH_Thesis_CC_Band'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_CC_Band
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_Band_band_core
import Theorems.Thm_RH_Thesis_CC_Band_cast_LamQ
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Thesis_CC_archKernel_zero_gt2
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_cumulative_bathtub
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Thesis_CC_primeComb_eq_zero_of_lt_two
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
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
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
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

section band
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

private theorem kappa2_le (j : ℕ) (hj : j ≤ 12) : kappa2 j ≤ archKernel (j : ℝ) := by
  have h0 := RH.Thesis.CC.archKernel_zero_gt2
  have h1 := RH.Thesis.CC.archKernel_ge_partial (j : ℝ) 100
  have key : kappa2 j ≤ -5.39 + ∑ n ∈ Finset.range 100, termK n (j : ℝ) := by
    interval_cases j <;>
      (simp only [kappa2, Finset.sum_range_succ, Finset.sum_range_zero, termK]; norm_num)
  linarith

private theorem cell_lower2 {j : ℕ} (hj : j ≤ 12) {τ : ℝ} (h1 : (j : ℝ) ≤ τ) (h2 : τ ≤ (j : ℝ) + 1) :
    phi2 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have ht : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hk : kappa2 j ≤ archKernel τ := (kappa2_le j hj).trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  unfold phi2
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ ((((j : ℝ) + 1)) ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ ((j : ℝ) + 1) ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc (((j : ℝ) + 1) ^ 2 + 1 / 4) ^ 2 * kappa2 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * kappa2 j := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk (by positivity)
  · have hP : ((j : ℝ) ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : (j : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : (j : ℝ) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk (not_lt.mp hneg) (by positivity)

private theorem tail_lower2 {τ : ℝ} (h : (12 : ℝ) < τ) : phi2 12 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk : kappa2 12 ≤ archKernel τ := by
    have := kappa2_le 12 le_rfl
    refine this.trans (RH.Thesis.Golden.archKernel_mono (by norm_num) ?_)
    norm_num; linarith
  have hκ : (0 : ℝ) ≤ kappa2 12 := by simp only [kappa2]; norm_num
  have hP : (((12 : ℕ) : ℝ)) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by
    have h12 : ((12 : ℕ) : ℝ) = 12 := by norm_num
    rw [h12]; nlinarith
  have hneg : ¬ kappa2 12 < 0 := not_lt.mpr hκ
  unfold phi2
  rw [if_neg hneg]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) hk hκ (by positivity)

end band

end qred

end RH.Thesis.CC

/-! # Hilbert–Schmidt band bounds (new) -/

namespace RH.Thesis.CC.Band
open MeasureTheory Set Real

section final8
open RH.Thesis

private lemma log_eight_fifths_le : Real.log (8 / 5 : ℝ) ≤ 0.4702 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (0.4702 : ℝ)) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- One band constant: for a window at level `x` with `log x ≤ 0.4702` and `T ∈ ℕ`. -/
private theorem band_gen {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.4702) (hh : IsWindow x h)
    (T : ℕ) (s θ : ℚ) (hs0 : 0 ≤ s) (hT7 : (2351 / 10000 : ℝ) * T ≤ 7)
    (hrr : 2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ)) ≤ 1)
    (hL : LamQ (2351 / 10000) 7 T ≤ s ^ 2)
    (hθ : (s : ℝ) + 6 * (2351 / 10000) * T * (2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ)))
      ≤ θ * 3.1415) :
    ∫ τ in Ioc 0 (T : ℝ), cosTransform h τ ^ 2 ≤ (θ : ℝ) * (π * ∫ w, h w ^ 2) := by
  have hsupp : ∀ w, (2351 / 10000 : ℝ) < |w| → h w = 0 := fun w hw =>
    hh.support w (by linarith)
  have hLr : Lam (2351 / 10000) 7 (cT (T : ℝ)) ≤ (s : ℝ) ^ 2 := by
    have := RH.Thesis.CC.Band.cast_LamQ (2351 / 10000) (T : ℚ) 7
    push_cast at this
    rw [← this]
    exact_mod_cast hL
  have hcore := RH.Thesis.CC.Band.band_core (M := 7) (a := 2351 / 10000) (T := (T : ℝ)) (by norm_num) (by positivity)
    hh.smooth.continuous hsupp (by simpa [mul_comm] using hT7) (by simpa using hrr)
    (RH.Thesis.CC.integrable_cosTransform_sq hh).integrableOn (s := (s : ℝ)) (by exact_mod_cast hs0) hLr
  refine hcore.trans ?_
  have hν : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hθ0 : (0 : ℝ) ≤ θ := by
    have : (0 : ℝ) ≤ (s : ℝ) + 6 * (2351 / 10000) * T * (2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ))) := by
      have : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
      positivity
    nlinarith
  calc (∫ w, h w ^ 2) * ((s : ℝ) + 6 * (2351 / 10000) * T * (2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ))))
      ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * 3.1415) := mul_le_mul_of_nonneg_left hθ hν
    _ ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * π) := by
        apply mul_le_mul_of_nonneg_left _ hν
        exact mul_le_mul_of_nonneg_left hπ hθ0
    _ = (θ : ℝ) * (π * ∫ w, h w ^ 2) := by ring

/-- **Band concentration for windows of level `x` with `log x ≤ 0.4702` (so `x ≤ 8/5`)**, proved through the
Hilbert–Schmidt bound on the truncated Taylor kernel: `∫_{(0,j]} ĥ² ≤ theta8 j · π ∫h²`, `j = 1..12`. -/
private theorem band8 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.4702) (hh : IsWindow x h) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : j ≤ 12) :
    ∫ τ in Ioc 0 (j : ℝ), cosTransform h τ ^ 2 ≤ theta8 j * (π * ∫ w, h w ^ 2) := by
  interval_cases j
  · exact band_gen hlog hh 1 (468 / 1000) (thetaq 1) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 2 (918 / 1000) (thetaq 2) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 3 (1337 / 1000) (thetaq 3) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 4 (1712 / 1000) (thetaq 4) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 5 (2036 / 1000) (thetaq 5) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 6 (2307 / 1000) (thetaq 6) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 7 (2526 / 1000) (thetaq 7) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 8 (2698 / 1000) (thetaq 8) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 9 (2830 / 1000) (thetaq 9) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 10 (2931 / 1000) (thetaq 10) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 11 (3012 / 1000) (thetaq 11) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 12 (3081 / 1000) (thetaq 12) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])

private theorem numeric_cert8 :
    0 ≤ phi2 12 + ∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta8 (i + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phi2, kappa2, theta8, thetaq]
  norm_num [min_def]

/-- The archimedean positivity at levels `1 < x`, `log x ≤ 0.4702`, from the proved band bound. -/
private theorem arch_nonneg_Q_8 {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hlog : Real.log x ≤ 0.4702) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  have hsq := RH.Thesis.CC.integrable_cosTransform_sq hh
  have hcb := RH.Thesis.CC.cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1) (T := π * ∫ w, h w ^ 2) (by norm_num) 12 phi2 theta8
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (RH.Thesis.CC.plancherel_window hh)
    (by
      intro j hj τ hτ
      apply cell_lower2 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail_lower2
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      simpa using band8 hlog hh j h1 h2)
  have hM0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hT0 : 0 ≤ π * ∫ w, h w ^ 2 := mul_nonneg Real.pi_pos.le hM0
  have hcert := numeric_cert8
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hcb
  have : phi2 12 * (π * ∫ w, h w ^ 2)
      + (∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta8 (i + 1)) * (π * ∫ w, h w ^ 2)
      = (phi2 12 + ∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta8 (i + 1)) * (π * ∫ w, h w ^ 2) := by
    ring
  rw [this]
  exact mul_nonneg hcert hT0

theorem _root_.P2MW.S_RH_Thesis_CC_Band_photonFree_le_eight_fifths.solution : ∀ x : ℝ, 1 < x → x ≤ 8 / 5 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro x hx hx' g hg hM
  have hlog : Real.log x ≤ 0.4702 :=
    (Real.log_le_log (by linarith) hx').trans log_eight_fifths_le
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q_8 hh hlog
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  have hlt : x < 2 := by linarith
  unfold weilForm
  rw [hM, RH.Thesis.CC.primeComb_eq_zero_of_lt_two hx hlt, e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end final8

/-! ## Level `17/10`: nodes at `j/2`, `j ≤ 24` -/

section level17
open RH.Thesis

/-! ### Lower bounds for `k(j/2)`, `j ≤ 24`, by kernel computation over `ℚ` -/

end level17

end RH.Thesis.CC.Band

end
