-- VENDORED from intake/raw/plans_2026-11-07/rung_two/RungTwo.lean@d79a9aeb (whole file, sealed as it is; source sha256 822a9935044aba9b3de944808a1b369b8201aeccdec902014c41794cdbd74c84): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cos
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_abs_archKernel_sub_log_le
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel
import Mathlib

/-!
# Rung two of the widening step: the flattening reduction and the assembly

`RH.Stitch.TransferStep.widen_core` at `n = 2` asks `0 ≤ weilForm 2 g` for every pole-free window `g` of level 3.
* `weilForm_two_eq`: on such a window the form is `(1/π) ∫_{τ>0} ĝ(τ)² K₂(τ) dτ`, `K₂ = k − √2 log 2 · cos(τ log 2)`.
* `K2_ge_m1`, `weilForm_two_ge`: above `τ = 45` the kernel is at least `m₁ = log(45/2π) − 17/45 − √2 log 2` (from the
  sealed `|k(τ) − log(τ/2π)| ≤ 17/τ`), so replacing it there by `m₁` lowers the form.
* `rung_two_of_lowBand`: rung two follows from the low-band inequality `LowBand`.
* `abs_integral_cos_le_of_moments`: a function on `[-a, a]` with vanishing moments below `n` has
  `|∫ r cos(τ w)| ≤ (∫ |r|) · expTail n (|τ| a)`.
* `lowBand_of_cert`: `LowBand` follows from a finite even orthogonal basis on `[-a, a]` (`BandBasis`) and a matrix
  certificate with small tails.
Open: an instance of `BandBasis` and the certificate's numbers (`NOTES.md`). Intake: not built, not in the DAG.
-/

namespace RH.RungTwo

open RH.Thesis MeasureTheory Set
open scoped ArithmeticFunction

/-- The level-2 kernel `K₂(τ) = k(τ) − √2 log 2 · cos(τ log 2)`. -/
noncomputable def K2 (τ : ℝ) : ℝ :=
  archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)

/-- The flattening constant `m₁ = log(45/2π) − 17/45 − √2 log 2` (≈ 0.6107). -/
noncomputable def m1 : ℝ :=
  Real.log (45 / (2 * Real.pi)) - 17 / 45 - Real.sqrt 2 * Real.log 2

theorem primeComb_two (g : ℝ → ℝ) :
    primeComb 2 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
  unfold primeComb
  have h2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [h2]
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  rw [Finset.sum_pair (by norm_num)]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

theorem weilForm_two_eq {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    weilForm 2 g = 1 / Real.pi * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * K2 τ := by
  have hA := RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg (Real.log 2)
  have hi1 := RH.Bet.integrableOn_sq_arch hg
  have hi2 := RH.Hammer.WeilCohnElkies.integrableOn_sq_cos hg (Real.log 2)
  have hsplit : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * K2 τ =
      (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) -
        Real.sqrt 2 * Real.log 2 * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2) := by
    rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _)]
    congr 1; funext τ; unfold K2; ring
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  unfold weilForm
  rw [hM, primeComb_two, hA, hsplit]
  field_simp
  linear_combination (Real.log 2 * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (Real.log 2 * τ)) * hss

theorem K2_ge_m1 {τ : ℝ} (hτ : 45 ≤ τ) : m1 ≤ K2 τ := by
  have h := RH.Plans.DigammaFix.ArchLogSharp.abs_archKernel_sub_log_le (τ := τ) (by linarith)
  have hl : Real.log (45 / (2 * Real.pi)) ≤ Real.log (τ / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have h17 : 17 / τ ≤ 17 / 45 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hc : Real.cos (τ * Real.log 2) ≤ 1 := Real.cos_le_one _
  have hpos : 0 ≤ Real.sqrt 2 * Real.log 2 := by positivity
  have hlow := (abs_le.mp h).1
  unfold K2 m1
  nlinarith

/-- **The flattening inequality**: on a pole-free window of level 3,
`m₁ ∫ g² + (1/π) ∫_{(0,45]} ĝ² (K₂ − m₁) ≤ weilForm 2 g`. -/
theorem weilForm_two_ge {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    m1 * (∫ w, g w ^ 2) + 1 / Real.pi * ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * (K2 τ - m1)
      ≤ weilForm 2 g := by
  rw [weilForm_two_eq hg hM]
  have hP := RH.Thesis.CC.plancherel_window hg
  have hsq : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  have hi1 := RH.Bet.integrableOn_sq_arch hg
  have hi2 := RH.Hammer.WeilCohnElkies.integrableOn_sq_cos hg (Real.log 2)
  have hK : IntegrableOn (fun τ => cosTransform g τ ^ 2 * K2 τ) (Ioi 0) := by
    have := hi1.sub (hi2.const_mul (Real.sqrt 2 * Real.log 2))
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, K2]; ring
  have hU : Ioi (0 : ℝ) = Ioc 0 45 ∪ Ioi 45 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hD : Disjoint (Ioc (0 : ℝ) 45) (Ioi 45) := Ioc_disjoint_Ioi le_rfl
  have hKs : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * K2 τ =
      (∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * K2 τ) + ∫ τ in Ioi (45 : ℝ), cosTransform g τ ^ 2 * K2 τ := by
    rw [hU] at hK ⊢
    exact setIntegral_union hD measurableSet_Ioi (hK.mono_set subset_union_left) (hK.mono_set subset_union_right)
  have hSs : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 =
      (∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2) + ∫ τ in Ioi (45 : ℝ), cosTransform g τ ^ 2 := by
    rw [hU]
    exact setIntegral_union hD measurableSet_Ioi hsq.integrableOn hsq.integrableOn
  have hhigh : m1 * ∫ τ in Ioi (45 : ℝ), cosTransform g τ ^ 2 ≤
      ∫ τ in Ioi (45 : ℝ), cosTransform g τ ^ 2 * K2 τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hsq.integrableOn.const_mul _) (hK.mono_set (Ioi_subset_Ioi (by norm_num)))
      measurableSet_Ioi (fun τ hτ => ?_)
    have := K2_ge_m1 (le_of_lt (mem_Ioi.mp hτ))
    nlinarith [sq_nonneg (cosTransform g τ)]
  have hlow : ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * (K2 τ - m1) =
      (∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * K2 τ) - m1 * ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 := by
    rw [← integral_const_mul, ← integral_sub (hK.mono_set (Ioc_subset_Ioi_self)) (hsq.integrableOn.const_mul _)]
    congr 1; funext τ; ring
  rw [hlow]
  rw [hKs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg2 : ∫ w, g w ^ 2 = (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
    rw [hP]; field_simp
  rw [hg2, hSs]
  have := hhigh
  rw [show m1 * (1 / Real.pi * ((∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2) + ∫ τ in Ioi (45 : ℝ), cosTransform g τ ^ 2))
      + 1 / Real.pi * ((∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * K2 τ) - m1 * ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2)
      = 1 / Real.pi * ((∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * K2 τ) + m1 * ∫ τ in Ioi (45 : ℝ), cosTransform g τ ^ 2) by ring]
  gcongr

/-! ## The remainder has no low frequencies

A function on `[-a, a]` whose moments of order `< n` vanish has, at frequency `τ`, a cosine transform bounded by
`(∫ |r|) · (e^{|τ| a} − Σ_{m<n} (|τ| a)^m/m!)`: the cosine minus its Taylor polynomial in `w`, which `r` cannot see. -/

/-- The exponential tail `e^t − Σ_{m<n} t^m/m!`. -/
noncomputable def expTail (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp t - ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)

theorem expTail_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expTail n x := by
  unfold expTail; linarith [Real.sum_le_exp_of_nonneg hx n]

theorem hasDerivAt_expSum (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => ∑ m ∈ Finset.range (k + 1), t ^ m / (m.factorial : ℝ))
      (∑ m ∈ Finset.range k, x ^ m / (m.factorial : ℝ)) x := by
  induction k with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ j ih =>
    have h := ih.add ((hasDerivAt_pow (j + 1) x).div_const ((j + 1).factorial : ℝ))
    have hf : (fun t => ∑ m ∈ Finset.range (j + 1 + 1), t ^ m / (m.factorial : ℝ)) =
        (fun t => ∑ m ∈ Finset.range (j + 1), t ^ m / (m.factorial : ℝ)) +
          fun t => t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      funext t; simp [Finset.sum_range_succ]
    rw [hf]
    refine h.congr_deriv ?_
    rw [Finset.sum_range_succ, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp

theorem expTail_mono (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : expTail n s ≤ expTail n t := by
  cases n with
  | zero =>
    simp only [expTail, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact Real.exp_le_exp.mpr hst
  | succ k =>
    have hderiv : ∀ x, HasDerivAt (expTail (k + 1)) (expTail k x) x := fun x =>
      (Real.hasDerivAt_exp x).sub (hasDerivAt_expSum k x)
    exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]; exact expTail_nonneg k (le_of_lt hx)) hs (le_trans hs hst) hst

/-- The cosine minus its Taylor polynomial (in `w`, of degree `< n`) is at most the exponential tail. -/
theorem abs_cos_sub_taylor_le (τ w : ℝ) (n : ℕ) :
    |Real.cos (τ * w) - ∑ m ∈ Finset.range n, ((Complex.I * τ) ^ m / (m.factorial : ℂ)).re * w ^ m|
      ≤ expTail n (|τ| * |w|) := by
  have key : Real.cos (τ * w) - ∑ m ∈ Finset.range n, ((Complex.I * τ) ^ m / (m.factorial : ℂ)).re * w ^ m
      = (Complex.exp (Complex.I * τ * w) - ∑ m ∈ Finset.range n, (Complex.I * τ * w) ^ m / (m.factorial : ℂ)).re := by
    rw [Complex.sub_re, Complex.re_sum]
    congr 1
    · rw [show Complex.I * τ * w = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact (Complex.exp_ofReal_mul_I_re _).symm
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [show (Complex.I * τ * w) ^ m / (m.factorial : ℂ)
          = ((Complex.I * τ) ^ m / (m.factorial : ℂ)) * ((w ^ m : ℝ) : ℂ) by push_cast; ring,
        Complex.re_mul_ofReal]
  rw [key]
  calc _ ≤ ‖Complex.exp (Complex.I * τ * w) - ∑ m ∈ Finset.range n, (Complex.I * τ * w) ^ m / (m.factorial : ℂ)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ Real.exp ‖Complex.I * τ * w‖ - ∑ m ∈ Finset.range n, ‖Complex.I * τ * w‖ ^ m / (m.factorial : ℝ) :=
        Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ _
    _ = expTail n (|τ| * |w|) := by
        unfold expTail
        have : ‖Complex.I * τ * w‖ = |τ| * |w| := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
        rw [this]

/-- **No low frequencies in the remainder**: a function supported in `[-a, a]` with vanishing moments of order
`< n` has `|∫ r(w) cos(τ w) dw| ≤ (∫ |r|) · (e^{|τ| a} − Σ_{m<n} (|τ| a)^m/m!)`. -/
theorem abs_integral_cos_le_of_moments {r : ℝ → ℝ} {a : ℝ} (τ : ℝ) (n : ℕ) (ha : 0 ≤ a)
    (hr : Integrable r) (hsupp : ∀ w, a < |w| → r w = 0)
    (hmom : ∀ m < n, ∫ w, r w * w ^ m = 0) :
    |∫ w, r w * Real.cos (τ * w)| ≤ (∫ w, |r w|) * expTail n (|τ| * a) := by
  set c : ℕ → ℝ := fun m => ((Complex.I * τ) ^ m / (m.factorial : ℂ)).re
  set P : ℝ → ℝ := fun w => ∑ m ∈ Finset.range n, c m * w ^ m
  have hint_m : ∀ m, Integrable (fun w => r w * w ^ m) := by
    intro m
    refine Integrable.mono' (hr.norm.mul_const (a ^ m)) ?_ ?_
    · exact hr.aestronglyMeasurable.mul (continuous_pow m).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun w => ?_)
      by_cases hw : a < |w|
      · simp [hsupp w hw]
      · push_neg at hw
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
  have hP0 : ∫ w, r w * P w = 0 := by
    have : (fun w => r w * P w) = fun w => ∑ m ∈ Finset.range n, c m * (r w * w ^ m) := by
      funext w; simp only [P, Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => ?_); ring
    rw [this, integral_finset_sum _ (fun m _ => (hint_m m).const_mul _)]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    rw [integral_const_mul, hmom m (Finset.mem_range.mp hm), mul_zero]
  have hcosI : Integrable (fun w => r w * Real.cos (τ * w)) := by
    refine Integrable.mono' hr.norm ?_ ?_
    · exact hr.aestronglyMeasurable.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun w => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hPI : Integrable (fun w => r w * P w) := by
    have : (fun w => r w * P w) = fun w => ∑ m ∈ Finset.range n, c m * (r w * w ^ m) := by
      funext w; simp only [P, Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => ?_); ring
    rw [this]; exact integrable_finset_sum _ (fun m _ => (hint_m m).const_mul _)
  have hsplit : ∫ w, r w * Real.cos (τ * w) = ∫ w, r w * (Real.cos (τ * w) - P w) := by
    rw [show (fun w => r w * (Real.cos (τ * w) - P w)) = fun w => r w * Real.cos (τ * w) - r w * P w by
      funext w; ring, integral_sub hcosI hPI, hP0, sub_zero]
  rw [hsplit]
  calc |∫ w, r w * (Real.cos (τ * w) - P w)| ≤ ∫ w, |r w * (Real.cos (τ * w) - P w)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, |r w| * expTail n (|τ| * a) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
          (hr.norm.mul_const _) (Filter.Eventually.of_forall (fun w => ?_))
        dsimp only
        rw [abs_mul]
        by_cases hw : a < |w|
        · simp [hsupp w hw]
        · push_neg at hw
          gcongr
          calc |Real.cos (τ * w) - P w| ≤ expTail n (|τ| * |w|) := abs_cos_sub_taylor_le τ w n
            _ ≤ expTail n (|τ| * a) := expTail_mono n (by positivity) (by gcongr)
    _ = (∫ w, |r w|) * expTail n (|τ| * a) := integral_mul_const _ _

/-! ## Helpers for the assembly -/

theorem integrable_of_bdd_supp {f : ℝ → ℝ} {a C : ℝ} (hf : AEStronglyMeasurable f)
    (hC : ∀ w, |f w| ≤ C) (hs : ∀ w, a < |w| → f w = 0) : Integrable f := by
  have hI : Integrable ((Icc (-a) a).indicator (fun _ : ℝ => C)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine Integrable.mono' hI hf (Filter.Eventually.of_forall (fun w => ?_))
  by_cases hw : a < |w|
  · rw [hs w hw, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_trans (abs_nonneg _) (hC w)) w
  · push_neg at hw
    have hm : w ∈ Icc (-a) a := ⟨(abs_le.mp hw).1, (abs_le.mp hw).2⟩
    rw [Set.indicator_of_mem hm, Real.norm_eq_abs]
    exact hC w

theorem continuous_cosTransform {f : ℝ → ℝ} (hf : Integrable f) : Continuous (cosTransform f) := by
  unfold cosTransform
  refine continuous_of_dominated (bound := fun w => |f w|) ?_ ?_ hf.abs ?_
  · intro τ
    exact hf.aestronglyMeasurable.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro τ
    refine Filter.Eventually.of_forall (fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · refine Filter.Eventually.of_forall (fun w => ?_)
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

theorem abs_cosTransform_le {f : ℝ → ℝ} (hf : Integrable f) (τ : ℝ) : |cosTransform f τ| ≤ ∫ w, |f w| := by
  unfold cosTransform
  calc |∫ w, f w * Real.cos (τ * w)| ≤ ∫ w, |f w * Real.cos (τ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |f w| := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hf.abs
          (Filter.Eventually.of_forall (fun w => ?_))
        dsimp only
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Cauchy–Schwarz on `[-a, a]`: `(∫ |f|)² ≤ 2a ∫ f²`. -/
theorem sq_integral_abs_le {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hf : Integrable f)
    (hf2 : Integrable (fun w => f w ^ 2)) (hs : ∀ w, a < |w| → f w = 0) :
    (∫ w, |f w|) ^ 2 ≤ 2 * a * ∫ w, f w ^ 2 := by
  set A := ∫ w, |f w|
  set B := ∫ w, f w ^ 2
  set t := A / (2 * a)
  have hsupp_int : ∀ (h : ℝ → ℝ), (∀ w, a < |w| → h w = 0) → ∫ w, h w = ∫ w in Icc (-a) a, h w := by
    intro h hh
    rw [← integral_indicator measurableSet_Icc]
    congr 1; funext w
    by_cases hw : a < |w|
    · rw [hh w hw, Set.indicator_of_notMem]
      intro hm; exact absurd (abs_le.mpr ⟨hm.1, hm.2⟩) (not_le.mpr hw)
    · push_neg at hw
      rw [Set.indicator_of_mem (show w ∈ Icc (-a) a from ⟨(abs_le.mp hw).1, (abs_le.mp hw).2⟩)]
  have hA : A = ∫ w in Icc (-a) a, |f w| := hsupp_int (fun w => |f w|) (fun w hw => by simp [hs w hw])
  have hB : B = ∫ w in Icc (-a) a, f w ^ 2 := hsupp_int (fun w => f w ^ 2) (fun w hw => by simp [hs w hw])
  have h0 : 0 ≤ ∫ w in Icc (-a) a, (|f w| - t) ^ 2 := setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
  have h1 : IntegrableOn (fun w => f w ^ 2 - 2 * t * |f w|) (Icc (-a) a) :=
    hf2.integrableOn.sub (hf.abs.integrableOn.const_mul (2 * t))
  have h2 : IntegrableOn (fun _ : ℝ => t ^ 2) (Icc (-a) a) := continuous_const.integrableOn_Icc
  have h3 : IntegrableOn (fun w => 2 * t * |f w|) (Icc (-a) a) := hf.abs.integrableOn.const_mul (2 * t)
  have hexp : ∫ w in Icc (-a) a, (|f w| - t) ^ 2 = B - 2 * t * A + t ^ 2 * (2 * a) := by
    have e : (fun w => (|f w| - t) ^ 2) = fun w => (f w ^ 2 - 2 * t * |f w|) + t ^ 2 := by
      funext w; rw [sub_sq, sq_abs]; ring
    rw [e, integral_add h1 h2, integral_sub hf2.integrableOn h3, integral_const_mul, setIntegral_const,
      ← hA, ← hB]
    simp only [Real.volume_real_Icc, smul_eq_mul]
    rw [max_eq_left (by linarith)]; ring
  rw [hexp] at h0
  have ha2 : 0 < 2 * a := by linarith
  have ht : t * (2 * a) = A := by simp only [t]; field_simp
  have ht2 : t ^ 2 * (2 * a) = t * A := by rw [← ht]; ring
  have htA : t * A ≤ B := by linarith
  have : A ^ 2 = 2 * a * (t * A) := by rw [← ht]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left htA ha2.le

/-- The closing step: `μ S² + c R² − X S R ≥ 0` when `X² ≤ 4 μ c`. -/
theorem quad_nonneg {μ c X S R : ℝ} (hμ : 0 < μ) (h : X ^ 2 ≤ 4 * μ * c) :
    0 ≤ μ * S ^ 2 + c * R ^ 2 - X * S * R := by
  nlinarith [sq_nonneg (2 * μ * S - X * R), sq_nonneg R]

/-- **The low-band inequality** (the remaining input of rung two): on every pole-free window of level 3,
`0 ≤ m₁ ∫ g² + (1/π) ∫_{(0,45]} ĝ² (K₂ − m₁)`. -/
def LowBand : Prop :=
  ∀ g : ℝ → ℝ, IsWindow 3 g → poleMoment g = 0 →
    0 ≤ m1 * (∫ w, g w ^ 2) + 1 / Real.pi * ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * (K2 τ - m1)

/-! ## The assembly: a finite certificate gives the low band -/

/-- The band form `(1/π) ∫_(0,45] f̂ ĥ (K₂ − m₁)`. -/
noncomputable def bandForm (f h : ℝ → ℝ) : ℝ :=
  1 / Real.pi * ∫ τ in Ioc (0 : ℝ) 45, cosTransform f τ * cosTransform h τ * (K2 τ - m1)

/-- A finite even basis on `[-a, a]`, `a = log 3 / 2`: orthogonal, spanning the even polynomials of degree `< n`,
with `cosh(w/2)` approximated to `ε` on `[-a, a]`. -/
structure BandBasis (N n : ℕ) where
  p : Fin N → ℝ → ℝ
  G : Fin N → ℝ
  B : Fin N → ℝ
  meas : ∀ i, Measurable (p i)
  bound : ∀ i w, |p i w| ≤ B i
  supp : ∀ i w, Real.log 3 / 2 < |w| → p i w = 0
  even : ∀ i w, p i (-w) = p i w
  orth : ∀ i j, ∫ w, p i w * p j w = if i = j then G i else 0
  Gpos : ∀ i, 0 < G i
  span : ∀ m < n, Even m → ∃ c : Fin N → ℝ, ∀ w, |w| ≤ Real.log 3 / 2 → w ^ m = ∑ i, c i * p i w
  ε : ℝ
  coshC : Fin N → ℝ
  cosh_le : ∀ w, |w| ≤ Real.log 3 / 2 → |Real.cosh (w / 2) - ∑ i, coshC i * p i w| ≤ ε

theorem continuous_K2 : Continuous K2 :=
  RH.ArchEnclosure.continuous_archKernel.sub
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))

/-- A pole-free window is orthogonal to `cosh(w/2)`. -/
theorem integral_cosh_eq_zero {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    ∫ w, g w * Real.cosh (w / 2) = 0 := by
  have hgc : Continuous g := hg.smooth.continuous
  have hcs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_Icc (a := -(Real.log 3 / 2)) (b := Real.log 3 / 2)) (fun w hw => by
      apply hg.support w
      by_contra h; push_neg at h; exact hw ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩)
  have i1 : Integrable (fun w => g w * Real.exp (w / 2)) :=
    (hgc.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).integrable_of_hasCompactSupport
      (hcs.mul_right)
  have i2 : Integrable (fun w => g w * Real.exp (-w / 2)) :=
    (hgc.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).integrable_of_hasCompactSupport
      (hcs.mul_right)
  have hrefl : ∫ w, g w * Real.exp (w / 2) = ∫ w, g w * Real.exp (-w / 2) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun w => g w * Real.exp (w / 2)) volume]
    congr 1; funext w; rw [hg.even]
  have hp : ∫ w, g w * Real.exp (-w / 2) = 0 := hM
  have e : (fun w => g w * Real.cosh (w / 2)) = fun w => (g w * Real.exp (w / 2) + g w * Real.exp (-w / 2)) / 2 := by
    funext w; rw [Real.cosh_eq]; ring_nf
  rw [e, integral_div, integral_add i1 i2, hrefl, hp]; norm_num

set_option maxHeartbeats 4000000 in
/-- **The assembly**: a finite basis and a matrix certificate with small tails give `LowBand`. -/
theorem lowBand_of_cert {N n : ℕ} (b : BandBasis N n) (M E μ ρ : ℝ)
    (hM : ∀ τ ∈ Ioc (0 : ℝ) 45, |K2 τ - m1| ≤ M) (hE : expTail n (45 * (Real.log 3 / 2)) ≤ E)
    (hμ : 0 < μ) (hρ : 0 ≤ ρ)
    (hcert : ∀ α : Fin N → ℝ, μ * ∑ i, b.G i * α i ^ 2 ≤
      m1 * ∑ i, b.G i * α i ^ 2 + ∑ i, ∑ j, α i * α j * bandForm (b.p i) (b.p j)
        + ρ * (∑ i, α i * ∫ w, b.p i w * Real.cosh (w / 2)) ^ 2)
    (htail : (2 * (Real.log 3 / 2) * (2 * 45 * M * E / Real.pi)) ^ 2 ≤
      4 * μ * (m1 - 2 * (Real.log 3 / 2) * (ρ * b.ε ^ 2 + 45 * M * E ^ 2 / Real.pi))) : LowBand := by
  intro g hg hM0
  set a := Real.log 3 / 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; have := Real.log_pos (by norm_num : (1 : ℝ) < 3); linarith
  have hgs : ∀ w, a < |w| → g w = 0 := fun w hw => hg.support w hw
  have hgc : Continuous g := hg.smooth.continuous
  have hcs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) (fun w hw => by
      apply hgs w; by_contra h; push_neg at h; exact hw ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩)
  obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support hcs
  -- the projection
  set α : Fin N → ℝ := fun i => (∫ w, g w * b.p i w) / b.G i with hα
  set s : ℝ → ℝ := fun w => ∑ i, α i * b.p i w with hs_def
  set r : ℝ → ℝ := fun w => g w - s w with hr_def
  have hInt : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ w, |f w| ≤ C) → (∀ w, a < |w| → f w = 0) →
      Integrable f := fun f hf ⟨C, hC⟩ hsu => integrable_of_bdd_supp hf.aestronglyMeasurable hC hsu
  have hgm : Measurable g := hgc.measurable
  have hpm := b.meas
  have hsm : Measurable s := Finset.measurable_sum _ (fun i _ => (hpm i).const_mul _)
  have hrm : Measurable r := hgm.sub hsm
  have hsB : ∀ w, |s w| ≤ ∑ i, |α i| * b.B i := by
    intro w
    calc |s w| ≤ ∑ i, |α i * b.p i w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |α i| * b.B i := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b.bound i w) (abs_nonneg _))
  have hgB : ∀ w, |g w| ≤ Cg := fun w => by rw [← Real.norm_eq_abs]; exact hCg w
  have hss : ∀ w, a < |w| → s w = 0 := fun w hw => by
    simp only [s]; exact Finset.sum_eq_zero (fun i _ => by rw [b.supp i w hw, mul_zero])
  have hrs : ∀ w, a < |w| → r w = 0 := fun w hw => by simp only [r]; rw [hgs w hw, hss w hw, sub_zero]
  have hrB : ∀ w, |r w| ≤ Cg + ∑ i, |α i| * b.B i := fun w => by
    simp only [r]; exact le_trans (abs_sub _ _) (add_le_add (hgB w) (hsB w))
  have hpI : ∀ i, Integrable (b.p i) := fun i => hInt _ (hpm i) ⟨b.B i, b.bound i⟩ (b.supp i)
  have hsI : Integrable s := hInt _ hsm ⟨_, hsB⟩ hss
  have hrI : Integrable r := hInt _ hrm ⟨_, hrB⟩ hrs
  have hgI : Integrable g := hgc.integrable_of_hasCompactSupport hcs
  have hprod : ∀ f h : ℝ → ℝ, Measurable f → Measurable h → (∃ C, ∀ w, |f w| ≤ C) → (∃ C, ∀ w, |h w| ≤ C) →
      (∀ w, a < |w| → f w = 0) → Integrable (fun w => f w * h w) := by
    intro f h hf hh ⟨C, hC⟩ ⟨D, hD⟩ hfs
    refine hInt _ (hf.mul hh) ⟨C * D, fun w => ?_⟩ (fun w hw => by simp [hfs w hw])
    rw [abs_mul]; exact mul_le_mul (hC w) (hD w) (abs_nonneg _) (le_trans (abs_nonneg _) (hC w))
  -- (A) the remainder is orthogonal to the basis
  have hgp : ∀ j, Integrable (fun w => g w * b.p j w) :=
    fun j => hprod _ _ hgm (hpm j) ⟨Cg, hgB⟩ ⟨_, b.bound j⟩ hgs
  have hpp : ∀ i j, Integrable (fun w => b.p i w * b.p j w) :=
    fun i j => hprod _ _ (hpm i) (hpm j) ⟨_, b.bound i⟩ ⟨_, b.bound j⟩ (b.supp i)
  have hsp : ∀ j, ∫ w, s w * b.p j w = α j * b.G j := by
    intro j
    have : (fun w => s w * b.p j w) = fun w => ∑ i, α i * (b.p i w * b.p j w) := by
      funext w; simp only [s, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [this, integral_finset_sum _ (fun i _ => (hpp i j).const_mul _)]
    simp_rw [integral_const_mul, b.orth]
    simp
  have hr_orth : ∀ j, ∫ w, r w * b.p j w = 0 := by
    intro j
    have : (fun w => r w * b.p j w) = fun w => g w * b.p j w - s w * b.p j w := by funext w; simp only [r]; ring
    rw [this, integral_sub (hgp j) (hprod _ _ hsm (hpm j) ⟨_, hsB⟩ ⟨_, b.bound j⟩ hss), hsp j]
    simp only [α]; field_simp [(b.Gpos j).ne']; ring
  -- (B) its moments below `n` vanish
  have hreven : ∀ w, r (-w) = r w := fun w => by
    simp only [r, s]; rw [hg.even]; congr 1; refine Finset.sum_congr rfl (fun i _ => by rw [b.even])
  have hmom : ∀ m < n, ∫ w, r w * w ^ m = 0 := by
    intro m hm
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨c, hc⟩ := b.span m hm he
      have : (fun w => r w * w ^ m) = fun w => ∑ i, c i * (r w * b.p i w) := by
        funext w
        by_cases hw : a < |w|
        · simp [hrs w hw]
        · push_neg at hw; rw [hc w hw, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
      rw [this, integral_finset_sum _ (fun i _ =>
        (hprod _ _ hrm (hpm i) ⟨_, hrB⟩ ⟨_, b.bound i⟩ hrs).const_mul _)]
      exact Finset.sum_eq_zero (fun i _ => by rw [integral_const_mul, hr_orth i, mul_zero])
    · have h1 : ∫ w, r w * w ^ m = ∫ w, r (-w) * (-w) ^ m := (MeasureTheory.integral_neg_eq_self (fun w => r w * w ^ m) volume).symm
      have h2 : (fun w => r (-w) * (-w) ^ m) = fun w => -(r w * w ^ m) := by
        funext w; rw [hreven, Odd.neg_pow ho]; ring
      rw [h2, integral_neg] at h1
      linarith
  -- (C) the remainder has no low frequencies
  have hr_hat : ∀ τ ∈ Ioc (0 : ℝ) 45, |cosTransform r τ| ≤ (∫ w, |r w|) * E := by
    intro τ hτ
    have h := abs_integral_cos_le_of_moments τ n ha.le hrI hrs hmom
    have hτa : |τ| * a ≤ 45 * a := by
      rw [abs_of_pos hτ.1]; exact mul_le_mul_of_nonneg_right hτ.2 ha.le
    calc |cosTransform r τ| ≤ (∫ w, |r w|) * expTail n (|τ| * a) := h
      _ ≤ (∫ w, |r w|) * E := mul_le_mul_of_nonneg_left
          (le_trans (expTail_mono n (by positivity) hτa) hE) (integral_nonneg (fun _ => abs_nonneg _))
  -- (D) transforms
  have hcos_int : ∀ f : ℝ → ℝ, Integrable f → ∀ τ, Integrable (fun w => f w * Real.cos (τ * w)) := by
    intro f hf τ
    refine Integrable.mono' hf.norm (hf.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun w => ?_))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hghat : ∀ τ, cosTransform g τ = cosTransform s τ + cosTransform r τ := by
    intro τ; unfold cosTransform
    rw [← integral_add (hcos_int s hsI τ) (hcos_int r hrI τ)]
    congr 1; funext w; simp only [r]; ring
  have hshat : ∀ τ, cosTransform s τ = ∑ i, α i * cosTransform (b.p i) τ := by
    intro τ; unfold cosTransform
    have : (fun w => s w * Real.cos (τ * w)) = fun w => ∑ i, α i * (b.p i w * Real.cos (τ * w)) := by
      funext w; simp only [s, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [this, integral_finset_sum _ (fun i _ => (hcos_int _ (hpI i) τ).const_mul _)]
    simp_rw [integral_const_mul]
  -- (E) norms
  have hrp : ∀ i, Integrable (fun w => r w * b.p i w) :=
    fun i => hprod _ _ hrm (hpm i) ⟨_, hrB⟩ ⟨_, b.bound i⟩ hrs
  have hsr : ∫ w, s w * r w = 0 := by
    have : (fun w => s w * r w) = fun w => ∑ i, α i * (r w * b.p i w) := by
      funext w; simp only [s, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [this, integral_finset_sum _ (fun i _ => (hrp i).const_mul _)]
    exact Finset.sum_eq_zero (fun i _ => by rw [integral_const_mul, hr_orth i, mul_zero])
  have hs2I : Integrable (fun w => s w ^ 2) := by
    have := hprod _ _ hsm hsm ⟨_, hsB⟩ ⟨_, hsB⟩ hss; simpa [sq] using this
  have hr2I : Integrable (fun w => r w ^ 2) := by
    have := hprod _ _ hrm hrm ⟨_, hrB⟩ ⟨_, hrB⟩ hrs; simpa [sq] using this
  have hsrI : Integrable (fun w => s w * r w) := hprod _ _ hsm hrm ⟨_, hsB⟩ ⟨_, hrB⟩ hss
  have hg2 : ∫ w, g w ^ 2 = (∫ w, s w ^ 2) + ∫ w, r w ^ 2 := by
    have : (fun w => g w ^ 2) = fun w => (s w ^ 2 + r w ^ 2) + 2 * (s w * r w) := by
      funext w
      have e : g w = s w + r w := by simp only [r]; ring
      rw [e]; ring
    have hA : Integrable (fun w => s w ^ 2 + r w ^ 2) := hs2I.add hr2I
    have hB : Integrable (fun w => 2 * (s w * r w)) := hsrI.const_mul 2
    rw [this, integral_add hA hB, integral_add hs2I hr2I, integral_const_mul, hsr]; ring
  have hs2 : ∫ w, s w ^ 2 = ∑ i, b.G i * α i ^ 2 := by
    have : (fun w => s w ^ 2) = fun w => ∑ i, α i * (s w * b.p i w) := by
      funext w
      rw [sq]
      conv_lhs => rw [show s w * s w = s w * ∑ i, α i * b.p i w from rfl]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [this, integral_finset_sum _ (fun i _ =>
      (hprod _ _ hsm (hpm i) ⟨_, hsB⟩ ⟨_, b.bound i⟩ hss).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul, hsp i]; ring
  -- (F) the band integral
  set κ : ℝ → ℝ := fun τ => K2 τ - m1 with hκ
  have hκc : Continuous κ := continuous_K2.sub continuous_const
  have hpc : ∀ i, Continuous (cosTransform (b.p i)) := fun i => continuous_cosTransform (hpI i)
  have hsc : Continuous (cosTransform s) := continuous_cosTransform hsI
  have hrc : Continuous (cosTransform r) := continuous_cosTransform hrI
  have hband : ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * κ τ =
      (∑ i, ∑ j, α i * α j * ∫ τ in Ioc (0 : ℝ) 45, cosTransform (b.p i) τ * cosTransform (b.p j) τ * κ τ)
        + ∫ τ in Ioc (0 : ℝ) 45, (2 * cosTransform s τ * cosTransform r τ + cosTransform r τ ^ 2) * κ τ := by
    have e1 : (fun τ => cosTransform g τ ^ 2 * κ τ) = fun τ =>
        (∑ i, ∑ j, α i * α j * (cosTransform (b.p i) τ * cosTransform (b.p j) τ * κ τ))
          + (2 * cosTransform s τ * cosTransform r τ + cosTransform r τ ^ 2) * κ τ := by
      funext τ
      rw [hghat τ]
      have : cosTransform s τ ^ 2 = ∑ i, ∑ j, α i * α j * (cosTransform (b.p i) τ * cosTransform (b.p j) τ) := by
        rw [hshat τ, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
      have h2 : ∑ i, ∑ j, α i * α j * (cosTransform (b.p i) τ * cosTransform (b.p j) τ * κ τ)
          = (∑ i, ∑ j, α i * α j * (cosTransform (b.p i) τ * cosTransform (b.p j) τ)) * κ τ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
      rw [h2, ← this]; ring
    have hI1 : ∀ i j, IntegrableOn (fun τ => cosTransform (b.p i) τ * cosTransform (b.p j) τ * κ τ)
        (Ioc (0 : ℝ) 45) := fun i j => (((hpc i).mul (hpc j)).mul hκc).integrableOn_Ioc
    have hI2 : IntegrableOn (fun τ => (2 * cosTransform s τ * cosTransform r τ + cosTransform r τ ^ 2) * κ τ)
        (Ioc (0 : ℝ) 45) :=
      ((((continuous_const.mul hsc).mul hrc).add (hrc.pow 2)).mul hκc).integrableOn_Ioc
    rw [e1, integral_add (integrable_finset_sum _ (fun i _ => integrable_finset_sum _
      (fun j _ => (hI1 i j).const_mul _))) hI2, integral_finset_sum _ (fun i _ =>
        integrable_finset_sum _ (fun j _ => (hI1 i j).const_mul _))]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum _ (fun j _ => (hI1 i j).const_mul _)]
    simp_rw [integral_const_mul]
  -- (G) the cross and remainder terms
  set S1 := ∫ w, |s w| with hS1
  set R1 := ∫ w, |r w| with hR1
  have hS1n : 0 ≤ S1 := integral_nonneg (fun _ => abs_nonneg _)
  have hR1n : 0 ≤ R1 := integral_nonneg (fun _ => abs_nonneg _)
  have hEn : 0 ≤ E := le_trans (expTail_nonneg n (by positivity)) hE
  have hMn : 0 ≤ M := le_trans (abs_nonneg _) (hM 1 ⟨by norm_num, by norm_num⟩)
  have hrem : |∫ τ in Ioc (0 : ℝ) 45, (2 * cosTransform s τ * cosTransform r τ + cosTransform r τ ^ 2) * κ τ|
      ≤ (2 * S1 * (R1 * E) + (R1 * E) ^ 2) * M * 45 := by
    have hb : ∀ τ ∈ Ioc (0 : ℝ) 45,
        ‖(2 * cosTransform s τ * cosTransform r τ + cosTransform r τ ^ 2) * κ τ‖ ≤ (2 * S1 * (R1 * E) + (R1 * E) ^ 2) * M := by
      intro τ hτ
      have h1 := abs_cosTransform_le hsI τ
      have h2 := hr_hat τ hτ
      have h3 := hM τ hτ
      rw [Real.norm_eq_abs, abs_mul]
      have hRE : 0 ≤ R1 * E := mul_nonneg hR1n hEn
      have hx : |2 * cosTransform s τ * cosTransform r τ + cosTransform r τ ^ 2| ≤ 2 * S1 * (R1 * E) + (R1 * E) ^ 2 := by
        calc _ ≤ |2 * cosTransform s τ * cosTransform r τ| + |cosTransform r τ ^ 2| := abs_add_le _ _
          _ = 2 * |cosTransform s τ| * |cosTransform r τ| + |cosTransform r τ| ^ 2 := by
              rw [abs_mul, abs_mul, abs_two, abs_pow]
          _ ≤ 2 * S1 * (R1 * E) + (R1 * E) ^ 2 := by
              gcongr
      exact mul_le_mul hx h3 (abs_nonneg _) (by positivity)
    have h45 : volume (Ioc (0 : ℝ) 45) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hbd := norm_setIntegral_le_of_norm_le_const h45 hb
    have hvr : volume.real (Ioc (0 : ℝ) 45) = 45 := by
      rw [measureReal_def, Real.volume_Ioc]; norm_num
    rw [Real.norm_eq_abs, hvr] at hbd
    exact hbd
  -- (H) the pole constraint
  have hcoshI : ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ w, |f w| ≤ C) → (∀ w, a < |w| → f w = 0) →
      Integrable (fun w => f w * Real.cosh (w / 2)) := by
    intro f hf ⟨C, hC⟩ hfs
    refine hInt _ (hf.mul (Real.continuous_cosh.comp (continuous_id.div_const 2)).measurable)
      ⟨C * Real.cosh (a / 2), fun w => ?_⟩ (fun w hw => by simp [hfs w hw])
    by_cases hw : a < |w|
    · rw [hfs w hw, zero_mul, abs_zero]
      exact mul_nonneg (le_trans (abs_nonneg _) (hC w)) (Real.cosh_pos _).le
    · push_neg at hw
      rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
      refine mul_le_mul (hC w) ?_ (Real.cosh_pos _).le (le_trans (abs_nonneg _) (hC w))
      rw [Real.cosh_le_cosh, abs_div, abs_div, abs_two, abs_of_pos ha]
      linarith
  have hv : ∑ i, α i * ∫ w, b.p i w * Real.cosh (w / 2) = - ∫ w, r w * (Real.cosh (w / 2) - ∑ i, b.coshC i * b.p i w) := by
    have hpc' : ∀ i, Integrable (fun w => b.p i w * Real.cosh (w / 2)) :=
      fun i => hcoshI _ (hpm i) ⟨_, b.bound i⟩ (b.supp i)
    have hs_cosh : ∫ w, s w * Real.cosh (w / 2) = ∑ i, α i * ∫ w, b.p i w * Real.cosh (w / 2) := by
      have : (fun w => s w * Real.cosh (w / 2)) = fun w => ∑ i, α i * (b.p i w * Real.cosh (w / 2)) := by
        funext w; simp only [s, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
      rw [this, integral_finset_sum _ (fun i _ => (hpc' i).const_mul _)]
      simp_rw [integral_const_mul]
    have hzero := integral_cosh_eq_zero hg hM0
    have hsI' := hcoshI _ hsm ⟨_, hsB⟩ hss
    have hrI' := hcoshI _ hrm ⟨_, hrB⟩ hrs
    have hg_split : ∫ w, g w * Real.cosh (w / 2) = (∫ w, s w * Real.cosh (w / 2)) + ∫ w, r w * Real.cosh (w / 2) := by
      have e : (fun w => g w * Real.cosh (w / 2)) = fun w => s w * Real.cosh (w / 2) + r w * Real.cosh (w / 2) := by
        funext w; simp only [r]; ring
      rw [e]; exact integral_add hsI' hrI'
    have hr_split : ∫ w, r w * Real.cosh (w / 2) = ∫ w, r w * (Real.cosh (w / 2) - ∑ i, b.coshC i * b.p i w) := by
      have hsumI : Integrable (fun w => ∑ i, b.coshC i * (r w * b.p i w)) :=
        integrable_finset_sum _ (fun i _ => (hrp i).const_mul _)
      have h0 : ∫ w, ∑ i, b.coshC i * (r w * b.p i w) = 0 := by
        rw [integral_finset_sum _ (fun i _ => (hrp i).const_mul _)]
        exact Finset.sum_eq_zero (fun i _ => by rw [integral_const_mul, hr_orth i, mul_zero])
      have : (fun w => r w * (Real.cosh (w / 2) - ∑ i, b.coshC i * b.p i w)) =
          fun w => r w * Real.cosh (w / 2) - ∑ i, b.coshC i * (r w * b.p i w) := by
        funext w; rw [mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl (fun i _ => ?_); ring
      rw [this, integral_sub hrI' hsumI, h0, sub_zero]
    rw [← hs_cosh]; linarith [hg_split, hzero, hr_split]
  have hvb : |∑ i, α i * ∫ w, b.p i w * Real.cosh (w / 2)| ≤ b.ε * R1 := by
    rw [hv, abs_neg]
    calc |∫ w, r w * (Real.cosh (w / 2) - ∑ i, b.coshC i * b.p i w)|
        ≤ ∫ w, |r w * (Real.cosh (w / 2) - ∑ i, b.coshC i * b.p i w)| := abs_integral_le_integral_abs
      _ ≤ ∫ w, b.ε * |r w| := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
            (hrI.abs.const_mul _) (Filter.Eventually.of_forall (fun w => ?_))
          dsimp only
          by_cases hw : a < |w|
          · simp [hrs w hw]
          · push_neg at hw
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (b.cosh_le w hw) (abs_nonneg _)
      _ = b.ε * R1 := integral_const_mul _ _
  -- (I) combine
  have hcα := hcert α
  rw [← hs2] at hcα
  have hS2n : 0 ≤ ∫ w, s w ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hR2n : 0 ≤ ∫ w, r w ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hcsS : S1 ^ 2 ≤ 2 * a * ∫ w, s w ^ 2 := sq_integral_abs_le ha hsI hs2I hss
  have hcsR : R1 ^ 2 ≤ 2 * a * ∫ w, r w ^ 2 := sq_integral_abs_le ha hrI hr2I hrs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hXn : 0 ≤ 2 * 45 * M * E / Real.pi := by positivity
  have hYn : 0 ≤ 45 * M * E ^ 2 / Real.pi := by positivity
  have hbf : ∑ i, ∑ j, α i * α j * bandForm (b.p i) (b.p j) =
      1 / Real.pi * ∑ i, ∑ j, α i * α j *
        ∫ τ in Ioc (0 : ℝ) 45, cosTransform (b.p i) τ * cosTransform (b.p j) τ * κ τ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [bandForm]; ring
  set T := 1 / Real.pi * ∫ τ in Ioc (0 : ℝ) 45,
    (2 * cosTransform s τ * cosTransform r τ + cosTransform r τ ^ 2) * κ τ with hT
  have hΦ : m1 * (∫ w, g w ^ 2) + 1 / Real.pi * ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * (K2 τ - m1)
      = m1 * (∫ w, s w ^ 2) + m1 * (∫ w, r w ^ 2) + ∑ i, ∑ j, α i * α j * bandForm (b.p i) (b.p j) + T := by
    have e : ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * (K2 τ - m1) =
        ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * κ τ := rfl
    rw [hg2, e, hband, hbf, hT]; ring
  rw [hΦ]
  have hTb : -(2 * 45 * M * E / Real.pi * S1 * R1 + 45 * M * E ^ 2 / Real.pi * R1 ^ 2) ≤ T := by
    have h1 : |T| ≤ 2 * 45 * M * E / Real.pi * S1 * R1 + 45 * M * E ^ 2 / Real.pi * R1 ^ 2 := by
      rw [hT, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
      calc 1 / Real.pi * |_| ≤ 1 / Real.pi * ((2 * S1 * (R1 * E) + (R1 * E) ^ 2) * M * 45) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = 2 * 45 * M * E / Real.pi * S1 * R1 + 45 * M * E ^ 2 / Real.pi * R1 ^ 2 := by
            field_simp
    linarith [neg_abs_le T]
  have hv2 : (∑ i, α i * ∫ w, b.p i w * Real.cosh (w / 2)) ^ 2 ≤ (b.ε * R1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvb 2
  have hρv := mul_le_mul_of_nonneg_left hv2 hρ
  -- reduce to the quadratic form in √(∫ s²), √(∫ r²)
  have h2a : 0 < 2 * a := by linarith
  obtain ⟨σ, hσn, hσ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ 2 = ∫ w, s w ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt hS2n⟩
  obtain ⟨ϱ, hϱn, hϱ⟩ : ∃ ϱ : ℝ, 0 ≤ ϱ ∧ ϱ ^ 2 = ∫ w, r w ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt hR2n⟩
  obtain ⟨q, hqn, hq2⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = 2 * a := ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt h2a.le⟩
  have hS1b : S1 ≤ q * σ := by
    have : S1 ^ 2 ≤ (q * σ) ^ 2 := by rw [mul_pow, hq2, hσ]; exact hcsS
    exact (pow_le_pow_iff_left₀ hS1n (by positivity) two_ne_zero).mp this
  have hR1b : R1 ≤ q * ϱ := by
    have : R1 ^ 2 ≤ (q * ϱ) ^ 2 := by rw [mul_pow, hq2, hϱ]; exact hcsR
    exact (pow_le_pow_iff_left₀ hR1n (by positivity) two_ne_zero).mp this
  have hSR : S1 * R1 ≤ 2 * a * (σ * ϱ) := by
    calc S1 * R1 ≤ (q * σ) * (q * ϱ) := mul_le_mul hS1b hR1b hR1n (by positivity)
      _ = q ^ 2 * (σ * ϱ) := by ring
      _ = 2 * a * (σ * ϱ) := by rw [hq2]
  have hρε : 0 ≤ ρ * b.ε ^ 2 := mul_nonneg hρ (sq_nonneg _)
  have hRR' := mul_le_mul_of_nonneg_left hcsR (add_nonneg hρε hYn)
  have hSR' := mul_le_mul_of_nonneg_left hSR hXn
  have hq := quad_nonneg (S := σ) (R := ϱ) hμ (c := m1 - 2 * a * (ρ * b.ε ^ 2 + 45 * M * E ^ 2 / Real.pi))
    (X := 2 * a * (2 * 45 * M * E / Real.pi)) htail
  rw [hσ, hϱ] at hq
  nlinarith [hcα, hρv, hTb, hRR', hSR', hq]

/-- **Rung two from the low band**: `LowBand` gives `widen_core` at `n = 2`. -/
theorem rung_two_of_lowBand (h : LowBand) {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    0 ≤ weilForm 2 g :=
  le_trans (h g hg hM) (weilForm_two_ge hg hM)

end RH.RungTwo
