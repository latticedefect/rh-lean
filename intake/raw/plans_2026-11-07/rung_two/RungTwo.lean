import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cos
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Thesis_CC_plancherel_window
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_abs_archKernel_sub_log_le
import Mathlib

/-!
# Rung two of the widening step: the flattening reduction

`RH.Stitch.TransferStep.widen_core` at `n = 2` asks `0 ≤ weilForm 2 g` for every pole-free window `g` of level 3.
On such a window the form is `(1/π) ∫_{τ>0} ĝ(τ)² K₂(τ) dτ` with `K₂ = k − √2 log 2 · cos(τ log 2)`
(`weilForm_two_eq`). Above `τ = 45` the kernel is at least `m₁ = log(45/2π) − 17/45 − √2 log 2` (`K2_ge_m1`, from
the sealed `|k(τ) − log(τ/2π)| ≤ 17/τ`), so replacing it there by `m₁` lowers the form (`weilForm_two_ge`): rung two
follows from the low-band inequality `LowBand` (`rung_two_of_lowBand`).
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

/-- **The low-band inequality** (the remaining input of rung two): on every pole-free window of level 3,
`0 ≤ m₁ ∫ g² + (1/π) ∫_{(0,45]} ĝ² (K₂ − m₁)`. Numerically its minimum ratio to `∫ g²` is about `6.2 · 10⁻⁴`. -/
def LowBand : Prop :=
  ∀ g : ℝ → ℝ, IsWindow 3 g → poleMoment g = 0 →
    0 ≤ m1 * (∫ w, g w ^ 2) + 1 / Real.pi * ∫ τ in Ioc (0 : ℝ) 45, cosTransform g τ ^ 2 * (K2 τ - m1)

/-- **Rung two from the low band**: `LowBand` gives `widen_core` at `n = 2`. -/
theorem rung_two_of_lowBand (h : LowBand) {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    0 ≤ weilForm 2 g :=
  le_trans (h g hg hM) (weilForm_two_ge hg hM)

end RH.RungTwo
