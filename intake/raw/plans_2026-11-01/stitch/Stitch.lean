import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_CC_Band
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Theorems.Thm_RH_Thesis_Transfer_pfLevel_mono
import Theorems.Thm_RH_Thesis_Transfer_zeta_ne_zero_of_base_and_transfer
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

/-!
# The stitched argument for RH, with its holes named (2026-11-01)
Tom: "the main argument you could stitch to close Riemann with sorry and let a sonnet find it with all this meaty work".

`RH.Stitch.riemann_hypothesis_stitched : RiemannHypothesis` is built from the sealed reductions
(`zeta_ne_zero_of_base_and_transfer`, `riemann_hypothesis_of_zeta_ne_zero`), a **proved base case on all of `1 < x ≤ 2`**
(section `RH.Stitch.B2`), and **one** `sorry`, `RH.Stitch.TransferStep.widen_core` (see `HOLES.md`).

* Base case (was `base_gap`, now proved): photon-free positivity at every level `1 < x ≤ 2`, `photonFree_le_two`.
  The band method of `band/Band.lean` (Connes–Consani §3 reduction, certified digamma node bounds, cumulative bathtub)
  is run with one change: the Fourier mass of a window in `(0, T]` is bounded by the top **eigenvalue** of the degree-`2M`
  Taylor kernel (an exact rational `LDLᵀ` certificate that `Λ·G⁻¹ − C ⪰ 0`, all recomputed in the kernel) instead of its
  Hilbert–Schmidt norm.  Eigenvalue instead of the (larger) HS norm is what extends the reach from `17/10` to `2`.
  Nodes `T = j/4`, `j ≤ 64`; support half-width `347/1000 ≥ log 2 / 2`; the final bathtub sum is `+10.22` (exact).
  Kernel-checked throughout (`decide +kernel`); its dependencies are the three standard kernel facts (`#print axioms` at the bottom).
* Transfer (`RH.Stitch.TransferStep`): `transfer_step` is reduced to the integer statement `widen_core` and shown equivalent to it
  (`widen_core_of_step`); `widen_core` is exactly photon-free positivity at level `n + 1` (`widen_core_iff`), i.e. RH.
-/

namespace RH.Stitch.B2

open MeasureTheory Set Real
open RH.Thesis RH.Thesis.CC RH.Thesis.CC.Band

@[fun_prop] lemma cosPoly_cont (M : ℕ) : Continuous (cosPoly M) := by
  unfold cosPoly; fun_prop

lemma pow_two_mul_I (M : ℕ) (x : ℝ) :
    ((x : ℂ) * Complex.I) ^ (2 * M) = (((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]
  push_cast
  rw [pow_mul, ← mul_pow]
  ring_nf

lemma cosPoly_eq_re (M : ℕ) (x : ℝ) :
    cosPoly M x = (∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
  induction M with
  | zero => simp [cosPoly]
  | succ M ih =>
    have e : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, Complex.add_re, ← ih]
    have h1 : (((x : ℂ) * Complex.I) ^ (2 * M) / ((2 * M).factorial : ℂ)).re
        = (-1 : ℝ) ^ M * x ^ (2 * M) / ((2 * M).factorial : ℝ) := by
      rw [pow_two_mul_I]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    have h2 : (((x : ℂ) * Complex.I) ^ (2 * M + 1) / ((2 * M + 1).factorial : ℂ)).re = 0 := by
      rw [pow_succ, pow_two_mul_I]
      have : ((((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) * ((x : ℂ) * Complex.I) / (((2 * M + 1).factorial : ℕ) : ℂ))
          = ((((-1 : ℝ) ^ M * x ^ (2 * M) * x / ((2 * M + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [h2, h1]
    simp only [cosPoly, Finset.sum_range_succ]
    ring

/-- Taylor remainder for cosine (factor 2 from `Complex.exp_bound'`). -/
lemma cosPoly_bound (M : ℕ) (x : ℝ) (hx : |x| ≤ M) :
    |Real.cos x - cosPoly M x| ≤ 2 * (|x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * M) (by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith)
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
  have h1 : Real.cos x - cosPoly M x
      = ((Complex.exp ((x : ℂ) * Complex.I)) - ∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
    rw [cosPoly_eq_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re]
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans (hb.trans (le_of_eq ?_))
  ring


lemma cs_Icc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (u v : ℝ) :
    (∫ w in Icc u v, f w * g w) ^ 2 ≤ (∫ w in Icc u v, f w ^ 2) * (∫ w in Icc u v, g w ^ 2) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc u v) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  set A := ∫ w in Icc u v, f w ^ 2
  set B := ∫ w in Icc u v, g w ^ 2
  set C := ∫ w in Icc u v, f w * g w
  have key : ∀ t : ℝ, 0 ≤ B * t * t + (2 * C) * t + A := by
    intro t
    have h0 : 0 ≤ ∫ w in Icc u v, (f w + t * g w) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
    have e : ∫ w in Icc u v, (f w + t * g w) ^ 2
        = A + 2 * t * C + t ^ 2 * B := by
      have : (fun w => (f w + t * g w) ^ 2)
          = fun w => (f w ^ 2 + (2 * t) * (f w * g w)) + t ^ 2 * g w ^ 2 := by
        funext w; ring
      have i1 : IntegrableOn (fun w => f w ^ 2) (Icc u v) := hI (by fun_prop)
      have i2 : IntegrableOn (fun w => f w * g w) (Icc u v) := hI (by fun_prop)
      have i3 : IntegrableOn (fun w => g w ^ 2) (Icc u v) := hI (by fun_prop)
      have j12 : IntegrableOn (fun w => f w ^ 2 + 2 * t * (f w * g w)) (Icc u v) :=
        i1.add (i2.const_mul (2 * t))
      rw [this, integral_add j12 (i3.const_mul (t ^ 2)),
        integral_add i1 (i2.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    nlinarith [e, h0]
  have := discrim_le_zero (a := B) (b := 2 * C) (c := A) (fun t => by nlinarith [key t])
  unfold discrim at this
  nlinarith


lemma int_pow_even {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : ∫ w in Icc (-a) a, w ^ (2 * k) = gam a k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  unfold gam
  have : (-a) ^ (2 * k + 1) = -a ^ (2 * k + 1) := by
    rw [Odd.neg_pow ⟨k, rfl⟩]
  rw [this]
  push_cast
  ring

lemma poly_prod_int {a : ℝ} (ha : 0 ≤ a) (x y : ℕ → ℝ) (M : ℕ) :
    ∫ w in Icc (-a) a, (∑ m ∈ Finset.range M, x m * w ^ (2 * m)) * (∑ m ∈ Finset.range M, y m * w ^ (2 * m))
      = ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, x m * y m' * gam a (m + m') := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have e : (fun w : ℝ => (∑ m ∈ Finset.range M, x m * w ^ (2 * m)) * (∑ m ∈ Finset.range M, y m * w ^ (2 * m)))
      = fun w => ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, (x m * y m') * w ^ (2 * (m + m')) := by
    funext w
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
    rw [show 2 * (m + m') = 2 * m + 2 * m' by ring, pow_add]; ring
  rw [e, integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun m' _ => hI (by fun_prop)))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_finsetSum _ (fun m' _ => hI (by fun_prop))]
  refine Finset.sum_congr rfl (fun m' _ => ?_)
  rw [integral_const_mul, int_pow_even ha]

section hs
variable {M : ℕ} {c : ℕ → ℕ → ℝ}


lemma int_pow_Ioc {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ∫ τ in Ioc 0 T, τ ^ k = T ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [← intervalIntegral.integral_of_le hT, integral_pow]
  simp


section core
variable {M : ℕ} {h : ℝ → ℝ} {a : ℝ}

lemma ppoly_sq_int {h : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Ioc 0 T, ppoly h a M τ ^ 2 = qform h a M (cT T) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 T) := fun hF =>
    (hF.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have e : (fun τ => ppoly h a M τ ^ 2) = fun τ => ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
      (bco m * mom h a m * (bco n * mom h a n)) * τ ^ (2 * m + 2 * n) := by
    funext τ
    unfold ppoly
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [pow_add]; ring
  rw [e, integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => (hI (by fun_prop))))]
  calc ∑ m ∈ Finset.range M, ∫ τ in Ioc 0 T, ∑ n ∈ Finset.range M,
        (bco m * mom h a m * (bco n * mom h a n)) * τ ^ (2 * m + 2 * n)
      = ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
        (bco m * mom h a m * (bco n * mom h a n)) * (T ^ (2 * m + 2 * n + 1) / ((2 * m + 2 * n + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [integral_finsetSum _ (fun n _ => hI (by fun_prop))]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [integral_const_mul, int_pow_Ioc hT]
    _ = qform h a M (cT T) := by
        unfold qform cT
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring


section remainder
variable {h : ℝ → ℝ} {a : ℝ}
open RH.Thesis

lemma full_eq_Icc (hs : ∀ w, a < |w| → h w = 0) (F : ℝ → ℝ) :
    ∫ w, h w * F w = ∫ w in Icc (-a) a, h w * F w := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  have : a < |w| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hw
    rcases hw with h1 | h1
    · linarith [neg_abs_le w]
    · linarith [le_abs_self w]
  rw [hs w this, zero_mul]

lemma cosT_eq (hs : ∀ w, a < |w| → h w = 0) (τ : ℝ) :
    cosTransform h τ = ∫ w in Icc (-a) a, h w * Real.cos (τ * w) := full_eq_Icc hs _

lemma ppoly_eq (hc : Continuous h) (τ : ℝ) :
    ppoly h a M τ = ∫ w in Icc (-a) a, h w * cosPoly M (τ * w) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have e : (fun w => h w * cosPoly M (τ * w)) = fun w => ∑ m ∈ Finset.range M,
      (bco m * τ ^ (2 * m)) * (h w * w ^ (2 * m)) := by
    funext w
    unfold cosPoly bco
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [mul_pow]; ring
  rw [e, integral_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _)]
  unfold ppoly mom
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_const_mul]

lemma abs_cosT_le (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w in Icc (-a) a, |h w| := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rw [cosT_eq hs]
  refine (abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_on (hI (by fun_prop)) (hI (by fun_prop)) measurableSet_Icc (fun w _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma rho_bound (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) (ha : 0 ≤ a) {T τ : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (haT : a * T ≤ M) :
    |cosTransform h τ - ppoly h a M τ|
      ≤ (∫ w in Icc (-a) a, |h w|) * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ))) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rw [cosT_eq hs, ppoly_eq hc, ← integral_sub (hI (by fun_prop)) (hI (by fun_prop))]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_mul_const]
  refine setIntegral_mono_on (hI (by fun_prop)) ((hI (by fun_prop)).mul_const _) measurableSet_Icc (fun w hw => ?_)
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hw' : |τ * w| ≤ a * T := by
    rw [abs_mul, abs_of_nonneg hτ]
    have : |w| ≤ a := abs_le.mpr ⟨hw.1, hw.2⟩
    have := mul_le_mul hτT this (abs_nonneg w) (hτ.trans hτT)
    linarith
  have hb := cosPoly_bound M (τ * w) (hw'.trans haT)
  refine hb.trans ?_
  have hp : |τ * w| ^ (2 * M) ≤ (a * T) ^ (2 * M) := pow_le_pow_left₀ (abs_nonneg _) hw' _
  have hf : (0 : ℝ) < ((2 * M).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_le_mul_iff_of_pos_left (by norm_num)]
  exact div_le_div_of_nonneg_right hp hf.le


/-- `(∫_I |h|)² ≤ 2a · ∫ h²`. -/
lemma sq_L1_le (hc : Continuous h) (ha : 0 ≤ a) :
    (∫ w in Icc (-a) a, |h w|) ^ 2 ≤ (2 * a) * ∫ w in Icc (-a) a, h w ^ 2 := by
  have := cs_Icc (f := fun w => |h w|) (g := fun _ => (1 : ℝ)) hc.abs continuous_const (-a) a
  simp only [mul_one, sq_abs, one_pow] at this
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
  simp only [smul_eq_mul, mul_one] at this
  nlinarith [this]

theorem band_core_op {T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0)
    (haT : a * T ≤ M) (hr : 2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)) ≤ 1)
    (hint : IntegrableOn (fun τ => cosTransform h τ ^ 2) (Ioc 0 T)) {s : ℝ} (hs0 : 0 ≤ s)
    (hq : qform h a M (cT T) ≤ (∫ w in Icc (-a) a, h w ^ 2) * s) :
    ∫ τ in Ioc 0 T, cosTransform h τ ^ 2
      ≤ (∫ w, h w ^ 2) * (s + 6 * a * T * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)))) := by
  set r := 2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)) with hr_def
  have hr0 : 0 ≤ r := by positivity
  set ν := ∫ w in Icc (-a) a, h w ^ 2 with hν
  have hν0 : 0 ≤ ν := setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
  have hfull : ∫ w, h w ^ 2 = ν := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have : a < |w| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hw
      rcases hw with h1 | h1
      · linarith [neg_abs_le w]
      · linarith [le_abs_self w]
    rw [hs w this]; ring
  rw [hfull]
  set L := ∫ w in Icc (-a) a, |h w| with hL
  have hL0 : 0 ≤ L := setIntegral_nonneg measurableSet_Icc (fun w _ => abs_nonneg _)
  have hL2 : L ^ 2 ≤ (2 * a) * ν := sq_L1_le hc ha
  -- the polynomial part
  have hA : ∫ τ in Ioc 0 T, ppoly h a M τ ^ 2 ≤ ν * s := by
    rw [ppoly_sq_int hT]
    exact hq
  -- pointwise comparison
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 T) := fun hF =>
    (hF.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hpp : IntegrableOn (fun τ => ppoly h a M τ ^ 2) (Ioc 0 T) := by
    refine hI ?_
    unfold ppoly; fun_prop
  have hpt : ∀ τ ∈ Ioc 0 T, cosTransform h τ ^ 2 ≤ ppoly h a M τ ^ 2 + 3 * r * L ^ 2 := by
    intro τ hτ
    have hρ := rho_bound (M := M) hc hs ha hτ.1.le hτ.2 haT
    have hĥ := abs_cosT_le hc hs τ
    set ρ := cosTransform h τ - ppoly h a M τ with hρ_def
    have hρ' : |ρ| ≤ L * r := hρ
    have hp : ppoly h a M τ = cosTransform h τ - ρ := by rw [hρ_def]; ring
    have hLr : L * r ≤ L := by nlinarith
    have : cosTransform h τ ^ 2 - ppoly h a M τ ^ 2 = ρ * (2 * cosTransform h τ - ρ) := by
      rw [hp]; ring
    have h3 : ρ * (2 * cosTransform h τ - ρ) ≤ |ρ| * (2 * |cosTransform h τ| + |ρ|) := by
      calc ρ * (2 * cosTransform h τ - ρ) ≤ |ρ * (2 * cosTransform h τ - ρ)| := le_abs_self _
        _ = |ρ| * |2 * cosTransform h τ - ρ| := abs_mul _ _
        _ ≤ |ρ| * (2 * |cosTransform h τ| + |ρ|) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |2 * cosTransform h τ - ρ| ≤ |2 * cosTransform h τ| + |ρ| := abs_sub _ _
            _ = 2 * |cosTransform h τ| + |ρ| := by rw [abs_mul]; norm_num
    have h4 : |ρ| * (2 * |cosTransform h τ| + |ρ|) ≤ (L * r) * (2 * L + L) := by
      apply mul_le_mul hρ' (by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg hL0 hr0, mul_nonneg (mul_nonneg hL0 hr0) hL0]
  have hconst : IntegrableOn (fun _ : ℝ => 3 * r * L ^ 2) (Ioc 0 T) := hI continuous_const
  have hsum : IntegrableOn (fun τ => ppoly h a M τ ^ 2 + 3 * r * L ^ 2) (Ioc 0 T) := hpp.add hconst
  have hmono := setIntegral_mono_on hint hsum measurableSet_Ioc (fun τ hτ => hpt τ hτ)
  rw [integral_add hpp hconst, setIntegral_const] at hmono
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hmono
  simp only [smul_eq_mul, sub_zero] at hmono
  have h5 : T * (3 * r * L ^ 2) ≤ T * (3 * r * ((2 * a) * ν)) := by
    apply mul_le_mul_of_nonneg_left _ hT
    exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  nlinarith [hmono, hA, h5]


end remainder

end core

end hs

/-! ## The operator-norm certificate (replaces the Hilbert–Schmidt bound) -/

section cert
variable {h : ℝ → ℝ} {a : ℝ}

/-- Bessel for the monomials: `2 αᵀμ − αᵀ G α ≤ ∫_I h²` for every coefficient vector `α`
(from `0 ≤ ∫_I (h − Σ α_m v^{2m})²`). -/
lemma bessel_poly (ha : 0 ≤ a) (hc : Continuous h) (M : ℕ) (α : ℕ → ℝ) :
    2 * ∑ m ∈ Finset.range M, α m * mom h a m
      - ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, α m * α m' * gam a (m + m')
      ≤ ∫ w in Icc (-a) a, h w ^ 2 := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  set u : ℝ → ℝ := fun w => ∑ m ∈ Finset.range M, α m * w ^ (2 * m) with hu
  have huc : Continuous u := by simp only [hu]; fun_prop
  have h0 : 0 ≤ ∫ w in Icc (-a) a, (h w - u w) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
  have i1 : IntegrableOn (fun w => h w ^ 2) (Icc (-a) a) := hI (by fun_prop)
  have i2 : IntegrableOn (fun w => 2 * (h w * u w)) (Icc (-a) a) := (hI (by fun_prop)).const_mul 2
  have i3 : IntegrableOn (fun w => u w ^ 2) (Icc (-a) a) := hI (by fun_prop)
  have e1 : ∫ w in Icc (-a) a, (h w - u w) ^ 2
      = (∫ w in Icc (-a) a, h w ^ 2) - 2 * (∫ w in Icc (-a) a, h w * u w)
        + ∫ w in Icc (-a) a, u w ^ 2 := by
    have : (fun w => (h w - u w) ^ 2) = fun w => (h w ^ 2 - 2 * (h w * u w)) + u w ^ 2 := by
      funext w; ring
    have h12 : IntegrableOn (fun w => h w ^ 2 - 2 * (h w * u w)) (Icc (-a) a) := i1.sub i2
    rw [this, integral_add h12 i3, integral_sub i1 i2, integral_const_mul]
  have e2 : ∫ w in Icc (-a) a, h w * u w = ∑ m ∈ Finset.range M, α m * mom h a m := by
    have : (fun w => h w * u w) = fun w => ∑ m ∈ Finset.range M, α m * (h w * w ^ (2 * m)) := by
      funext w; simp only [hu]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [this, integral_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_const_mul]; rfl
  have e3 : ∫ w in Icc (-a) a, u w ^ 2
      = ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, α m * α m' * gam a (m + m') := by
    have := poly_prod_int ha α α M
    simpa [hu, sq] using this
  rw [e1, e2, e3] at h0
  linarith

/-- `Σ_m (Σ_n S m n μ_n) μ_m = Σ_i Σ_j S j i μ_i μ_j`. -/
lemma sum_Smu (M : ℕ) (S : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) :
    ∑ m ∈ Finset.range M, (∑ n ∈ Finset.range M, S m n * μ n) * μ m
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, S j i * μ i * μ j := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `Σ_n μ_n Σ_m c m n μ_m = Σ_i Σ_j c j i μ_i μ_j`. -/
lemma sum_cmu (M : ℕ) (c : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) :
    ∑ n ∈ Finset.range M, μ n * ∑ m ∈ Finset.range M, c m n * μ m
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, c j i * μ i * μ j := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma form_nonneg_of_ldl (M : ℕ) (N L : ℕ → ℕ → ℝ) (D : ℕ → ℝ)
    (hN : ∀ i < M, ∀ j < M, N i j = ∑ k ∈ Finset.range M, D k * L k i * L k j)
    (hD : ∀ k < M, 0 ≤ D k) (μ : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, N i j * μ i * μ j := by
  have key : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, N i j * μ i * μ j
      = ∑ k ∈ Finset.range M, D k * (L k i * μ i) * (L k j * μ j) := by
    intro i hi j hj
    rw [hN i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj), Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have e : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, N i j * μ i * μ j
      = ∑ k ∈ Finset.range M, D k * (∑ i ∈ Finset.range M, L k i * μ i) ^ 2 := by
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => key i hi j hj))]
    calc ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            D k * (L k i * μ i) * (L k j * μ j)
        = ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
            D k * (L k i * μ i) * (L k j * μ j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k ∈ Finset.range M, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
            D k * (L k i * μ i) * (L k j * μ j) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range M, D k * (∑ i ∈ Finset.range M, L k i * μ i) ^ 2 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e]
  exact Finset.sum_nonneg (fun k hk => mul_nonneg (hD k (Finset.mem_range.mp hk)) (sq_nonneg _))

/-- **The operator-norm bound.** `S` an exact inverse of the Gram matrix `G = (gam a (m+m'))`, and `ΛS − C` positive
semidefinite (witnessed by an `LDLᵀ`): then `μᵀ C μ ≤ Λ ν` for the moment vector `μ` of `h`. -/
lemma qform_le_of_ldl (ha : 0 ≤ a) (hc : Continuous h) (M : ℕ) (c S L : ℕ → ℕ → ℝ) (D : ℕ → ℝ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ)
    (hSG : ∀ m < M, ∀ n < M, ∑ m' ∈ Finset.range M, gam a (m + m') * S m' n = if m = n then 1 else 0)
    (hN : ∀ i < M, ∀ j < M, Λ * S j i - c j i = ∑ k ∈ Finset.range M, D k * L k i * L k j)
    (hD : ∀ k < M, 0 ≤ D k) :
    qform h a M c ≤ (∫ w in Icc (-a) a, h w ^ 2) * Λ := by
  set μ : ℕ → ℝ := mom h a with hμ
  set α : ℕ → ℝ := fun m => ∑ n ∈ Finset.range M, S m n * μ n with hα
  have hGα : ∀ m < M, ∑ m' ∈ Finset.range M, gam a (m + m') * α m' = μ m := by
    intro m hm
    have : ∑ m' ∈ Finset.range M, gam a (m + m') * α m'
        = ∑ n ∈ Finset.range M, (∑ m' ∈ Finset.range M, gam a (m + m') * S m' n) * μ n := by
      simp only [hα, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m' _ => by ring))
    rw [this]
    have e : ∀ n ∈ Finset.range M, (∑ m' ∈ Finset.range M, gam a (m + m') * S m' n) * μ n
        = if m = n then μ n else 0 := by
      intro n hn
      rw [hSG m hm n (Finset.mem_range.mp hn)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq (Finset.range M) m]
    simp [Finset.mem_range, hm]
  have hquad : ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, α m * α m' * gam a (m + m')
      = ∑ m ∈ Finset.range M, α m * μ m := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [← hGα m (Finset.mem_range.mp hm), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m' _ => by ring)
  have hB := bessel_poly (h := h) ha hc M α
  rw [hquad] at hB
  have hX : ∑ m ∈ Finset.range M, α m * μ m ≤ ∫ w in Icc (-a) a, h w ^ 2 := by linarith
  have hXe : ∑ m ∈ Finset.range M, α m * μ m
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, S j i * μ i * μ j := sum_Smu M S μ
  have hnn := form_nonneg_of_ldl M (fun i j => Λ * S j i - c j i) L D hN hD μ
  have hsplit : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (Λ * S j i - c j i) * μ i * μ j
      = Λ * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, S j i * μ i * μ j
        - ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, c j i * μ i * μ j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hsplit, ← hXe, ← sum_cmu] at hnn
  have hq : qform h a M c = ∑ n ∈ Finset.range M, μ n * ∑ m ∈ Finset.range M, c m n * μ m := rfl
  rw [hq]
  nlinarith [mul_le_mul_of_nonneg_left hX hΛ]

end cert

/-! ## The computational certificate over `ℚ` (all recomputed in the kernel) -/

section rat

/-- The rational Gram matrix of the monomials `v^{2m}` on `[-a, a]`. -/
def gramList (a : ℚ) (M : ℕ) : List (List ℚ) :=
  (List.range M).map fun i => (List.range M).map fun j => gq a (i + j)

def augment (A : List (List ℚ)) (M : ℕ) : List (List ℚ) :=
  (List.range M).map fun i => A.getD i [] ++ (List.range M).map fun j => if i = j then (1 : ℚ) else 0

/-- One Gauss–Jordan pivot at column `k` (no row swaps: the Gram matrix is positive definite). -/
def gjStep (M k : ℕ) (rows : List (List ℚ)) : List (List ℚ) :=
  let prow := rows.getD k []
  let pv := prow.getD k 1
  let prow' := prow.map (· / pv)
  (List.range M).map fun i =>
    if i = k then prow'
    else
      let r := rows.getD i []
      let f := r.getD k 0
      List.zipWith (fun x y => x - f * y) r prow'

/-- `G⁻¹` by Gauss–Jordan, exactly over `ℚ`. -/
def invList (a : ℚ) (M : ℕ) : List (List ℚ) :=
  ((List.range M).foldl (fun rows k => gjStep M k rows) (augment (gramList a M) M)).map (fun r => r.drop M)

def Sf (a : ℚ) (M : ℕ) (i j : ℕ) : ℚ := ((invList a M).getD i []).getD j 0

/-- The matrix `Λ S − C` of the certificate (`C = (c_{mn}(T))`, the Taylor kernel). -/
def Nf (a T Λ : ℚ) (M : ℕ) (i j : ℕ) : ℚ := Λ * Sf a M j i - cq T j i

/-- One step of the exact `LDLᵀ` (Doolittle) factorisation of `N`; the state is the list of columns of `L`
(unit lower triangular) and the list of pivots `D`. -/
def ldlStep (M : ℕ) (N : ℕ → ℕ → ℚ) (st : List (List ℚ) × List ℚ) (k : ℕ) : List (List ℚ) × List ℚ :=
  let r : ℕ → ℚ := fun i => N i k -
    (List.range k).foldl (fun acc p => acc + st.2.getD p 0 * (st.1.getD p []).getD i 0 * (st.1.getD p []).getD k 0) 0
  let d := r k
  let col : List ℚ := (List.range M).map fun i =>
    if i < k then 0 else if i = k then 1 else (if d = 0 then 0 else r i / d)
  (st.1 ++ [col], st.2 ++ [d])

def ldlData (M : ℕ) (N : ℕ → ℕ → ℚ) : List (List ℚ) × List ℚ :=
  (List.range M).foldl (ldlStep M N) ([], [])

def Lf (a T Λ : ℚ) (M : ℕ) (k i : ℕ) : ℚ := (((ldlData M (Nf a T Λ M)).1).getD k []).getD i 0
def Df (a T Λ : ℚ) (M : ℕ) (k : ℕ) : ℚ := ((ldlData M (Nf a T Λ M)).2).getD k 0

/-- The kernel-checked certificate at one node: `S` is an inverse of the Gram matrix, `Λ S − C = Lᵀ D L`, `D ≥ 0`. -/
def nodeCheck (a T Λ : ℚ) (M : ℕ) : Bool :=
  decide (∀ m < M, ∀ n < M, ∑ m' ∈ Finset.range M, gq a (m + m') * Sf a M m' n = if m = n then 1 else 0) &&
  decide (∀ i < M, ∀ j < M, Nf a T Λ M i j = ∑ k ∈ Finset.range M, Df a T Λ M k * Lf a T Λ M k i * Lf a T Λ M k j) &&
  decide (∀ k < M, 0 ≤ Df a T Λ M k)

/-- The numerical side conditions of a node. -/
def nodeNum (a T Λ θ : ℚ) (M : ℕ) : Bool :=
  decide (0 ≤ Λ) && decide (0 ≤ a) && decide (0 ≤ T) && decide (a * T ≤ (M : ℚ)) &&
  decide (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℚ)) ≤ 1) &&
  decide (Λ + 6 * a * T * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℚ))) ≤ θ * (31415 / 10000))

lemma cast_gq (a : ℚ) (k : ℕ) : ((gq a k : ℚ) : ℝ) = gam (a : ℝ) k := by
  unfold gq gam; push_cast; rfl

lemma cast_cq (T : ℚ) (m n : ℕ) : ((cq T m n : ℚ) : ℝ) = cT (T : ℝ) m n := by
  unfold cq bq cT bco; push_cast; rfl

/-- Soundness of the node certificate: the operator-norm bound on the Taylor form. -/
theorem qform_le_of_nodeCheck {h : ℝ → ℝ} {a T Λ : ℚ} {M : ℕ} (ha : 0 ≤ (a : ℝ)) (hΛ : 0 ≤ (Λ : ℝ))
    (hc : Continuous h) (hchk : nodeCheck a T Λ M = true) :
    qform h (a : ℝ) M (cT (T : ℝ)) ≤ (∫ w in Icc (-(a : ℝ)) a, h w ^ 2) * (Λ : ℝ) := by
  unfold nodeCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk
  refine qform_le_of_ldl (a := (a : ℝ)) ha hc M (cT (T : ℝ)) (fun i j => (Sf a M i j : ℝ))
    (fun k i => (Lf a T Λ M k i : ℝ)) (fun k => (Df a T Λ M k : ℝ)) hΛ ?_ ?_ ?_
  · intro m hm n hn
    have := congrArg (fun q : ℚ => (q : ℝ)) (h1 m hm n hn)
    simp only [Rat.cast_sum, Rat.cast_mul, cast_gq] at this
    rw [this]; split_ifs <;> simp
  · intro i hi j hj
    have := congrArg (fun q : ℚ => (q : ℝ)) (h2 i hi j hj)
    simp only [Nf, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, cast_cq] at this
    exact this
  · intro k hk
    exact_mod_cast h3 k hk

end rat
/-! ## Tables for level `2`: nodes `T = j/4`, `1 ≤ j ≤ 64` (generated by `gen_band2_tables.py`; every entry is re-checked in the kernel) -/

section tables

/-- The support half-width `a = 347/1000 ≥ log 2 / 2`. -/
def aQ : ℚ := 347 / 1000

/-- Taylor degree at node `j`. -/
def Mtab : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 4
  | 10 => 4
  | 11 => 5
  | 12 => 5
  | 13 => 5
  | 14 => 5
  | 15 => 5
  | 16 => 6
  | 17 => 6
  | 18 => 6
  | 19 => 6
  | 20 => 6
  | 21 => 6
  | 22 => 7
  | 23 => 7
  | 24 => 7
  | 25 => 7
  | 26 => 7
  | 27 => 7
  | 28 => 7
  | 29 => 8
  | 30 => 8
  | 31 => 8
  | 32 => 8
  | 33 => 8
  | 34 => 8
  | 35 => 8
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 10
  | 44 => 10
  | 45 => 10
  | 46 => 10
  | 47 => 10
  | 48 => 10
  | 49 => 10
  | 50 => 11
  | 51 => 11
  | 52 => 11
  | 53 => 11
  | 54 => 11
  | 55 => 11
  | 56 => 11
  | 57 => 11
  | 58 => 12
  | 59 => 12
  | 60 => 12
  | 61 => 12
  | 62 => 12
  | 63 => 12
  | 64 => 12
  | _ => 0

/-- Rounded-up operator norms `Λ_j ≥ λ_max(T_j)` of the Taylor kernel. -/
def Ltab : ℕ → ℚ
  | 1 => (2167 : ℚ) / 12500
  | 2 => (6917 : ℚ) / 20000
  | 3 => (25831 : ℚ) / 50000
  | 4 => (17121 : ℚ) / 25000
  | 5 => (21243 : ℚ) / 25000
  | 6 => (101053 : ℚ) / 100000
  | 7 => (58329 : ℚ) / 50000
  | 8 => (65863 : ℚ) / 50000
  | 9 => (29241 : ℚ) / 20000
  | 10 => (10003 : ℚ) / 6250
  | 11 => (173219 : ℚ) / 100000
  | 12 => (185689 : ℚ) / 100000
  | 13 => (1234 : ℚ) / 625
  | 14 => (10423 : ℚ) / 5000
  | 15 => (43749 : ℚ) / 20000
  | 16 => (228301 : ℚ) / 100000
  | 17 => (118569 : ℚ) / 50000
  | 18 => (122637 : ℚ) / 50000
  | 19 => (63183 : ℚ) / 25000
  | 20 => (259539 : ℚ) / 100000
  | 21 => (132863 : ℚ) / 50000
  | 22 => (271327 : ℚ) / 100000
  | 23 => (138189 : ℚ) / 50000
  | 24 => (56183 : ℚ) / 20000
  | 25 => (17811 : ℚ) / 6250
  | 26 => (288599 : ℚ) / 100000
  | 27 => (14591 : ℚ) / 5000
  | 28 => (147337 : ℚ) / 50000
  | 29 => (297197 : ℚ) / 100000
  | 30 => (299419 : ℚ) / 100000
  | 31 => (75343 : ℚ) / 25000
  | 32 => (75771 : ℚ) / 25000
  | 33 => (304581 : ℚ) / 100000
  | 34 => (9559 : ℚ) / 3125
  | 35 => (12281 : ℚ) / 4000
  | 36 => (154007 : ℚ) / 50000
  | 37 => (38609 : ℚ) / 12500
  | 38 => (61923 : ℚ) / 20000
  | 39 => (310257 : ℚ) / 100000
  | 40 => (77703 : ℚ) / 25000
  | 41 => (31129 : ℚ) / 10000
  | 42 => (311703 : ℚ) / 100000
  | 43 => (312057 : ℚ) / 100000
  | 44 => (156181 : ℚ) / 50000
  | 45 => (312623 : ℚ) / 100000
  | 46 => (19553 : ℚ) / 6250
  | 47 => (3913 : ℚ) / 1250
  | 48 => (62641 : ℚ) / 20000
  | 49 => (156673 : ℚ) / 50000
  | 50 => (156733 : ℚ) / 50000
  | 51 => (313569 : ℚ) / 100000
  | 52 => (313657 : ℚ) / 100000
  | 53 => (78433 : ℚ) / 25000
  | 54 => (78449 : ℚ) / 25000
  | 55 => (313851 : ℚ) / 100000
  | 56 => (156949 : ℚ) / 50000
  | 57 => (313937 : ℚ) / 100000
  | 58 => (313971 : ℚ) / 100000
  | 59 => (157 : ℚ) / 50
  | 60 => (39253 : ℚ) / 12500
  | 61 => (62809 : ℚ) / 20000
  | 62 => (314063 : ℚ) / 100000
  | 63 => (157039 : ℚ) / 50000
  | 64 => (314091 : ℚ) / 100000
  | _ => 0

/-- Band constants `θ_j`. -/
def thtab : ℕ → ℚ
  | 1 => (69 : ℚ) / 1250
  | 2 => (551 : ℚ) / 5000
  | 3 => (329 : ℚ) / 2000
  | 4 => (2181 : ℚ) / 10000
  | 5 => (541 : ℚ) / 2000
  | 6 => (3217 : ℚ) / 10000
  | 7 => (1857 : ℚ) / 5000
  | 8 => (2097 : ℚ) / 5000
  | 9 => (931 : ℚ) / 2000
  | 10 => (1019 : ℚ) / 2000
  | 11 => (2757 : ℚ) / 5000
  | 12 => (5911 : ℚ) / 10000
  | 13 => (1257 : ℚ) / 2000
  | 14 => (1659 : ℚ) / 2500
  | 15 => (1741 : ℚ) / 2500
  | 16 => (1817 : ℚ) / 2500
  | 17 => (7549 : ℚ) / 10000
  | 18 => (488 : ℚ) / 625
  | 19 => (1609 : ℚ) / 2000
  | 20 => (4131 : ℚ) / 5000
  | 21 => (8459 : ℚ) / 10000
  | 22 => (8637 : ℚ) / 10000
  | 23 => (4399 : ℚ) / 5000
  | 24 => (8943 : ℚ) / 10000
  | 25 => (567 : ℚ) / 625
  | 26 => (9187 : ℚ) / 10000
  | 27 => (929 : ℚ) / 1000
  | 28 => (9381 : ℚ) / 10000
  | 29 => (9461 : ℚ) / 10000
  | 30 => (2383 : ℚ) / 2500
  | 31 => (4797 : ℚ) / 5000
  | 32 => (603 : ℚ) / 625
  | 33 => (606 : ℚ) / 625
  | 34 => (4869 : ℚ) / 5000
  | 35 => (4887 : ℚ) / 5000
  | 36 => (1961 : ℚ) / 2000
  | 37 => (9833 : ℚ) / 10000
  | 38 => (616 : ℚ) / 625
  | 39 => (9877 : ℚ) / 10000
  | 40 => (4947 : ℚ) / 5000
  | 41 => (991 : ℚ) / 1000
  | 42 => (9923 : ℚ) / 10000
  | 43 => (4967 : ℚ) / 5000
  | 44 => (1243 : ℚ) / 1250
  | 45 => (622 : ℚ) / 625
  | 46 => (9959 : ℚ) / 10000
  | 47 => (1993 : ℚ) / 2000
  | 48 => (9971 : ℚ) / 10000
  | 49 => (399 : ℚ) / 400
  | 50 => (9979 : ℚ) / 10000
  | 51 => (4991 : ℚ) / 5000
  | 52 => (1997 : ℚ) / 2000
  | 53 => (9987 : ℚ) / 10000
  | 54 => (9989 : ℚ) / 10000
  | 55 => (9991 : ℚ) / 10000
  | 56 => (9993 : ℚ) / 10000
  | 57 => (4997 : ℚ) / 5000
  | 58 => (1999 : ℚ) / 2000
  | 59 => (2499 : ℚ) / 2500
  | 60 => (9997 : ℚ) / 10000
  | 61 => (9997 : ℚ) / 10000
  | 62 => (4999 : ℚ) / 5000
  | 63 => (4999 : ℚ) / 5000
  | 64 => (9999 : ℚ) / 10000
  | _ => 0

/-- Rounded-down lower bounds for `k(j/4)`, `j = 0..64`. -/
def kaptab : ℕ → ℚ
  | 0 => (-539 : ℚ) / 100
  | 1 => (-114493 : ℚ) / 25000
  | 2 => (-334983 : ℚ) / 100000
  | 3 => (-126689 : ℚ) / 50000
  | 4 => (-102149 : ℚ) / 50000
  | 5 => (-86273 : ℚ) / 50000
  | 6 => (-149897 : ℚ) / 100000
  | 7 => (-132357 : ℚ) / 100000
  | 8 => (-117941 : ℚ) / 100000
  | 9 => (-26401 : ℚ) / 25000
  | 10 => (-23689 : ℚ) / 25000
  | 11 => (-85037 : ℚ) / 100000
  | 12 => (-38107 : ℚ) / 50000
  | 13 => (-68127 : ℚ) / 100000
  | 14 => (-12131 : ℚ) / 20000
  | 15 => (-53709 : ℚ) / 100000
  | 16 => (-47219 : ℚ) / 100000
  | 17 => (-41127 : ℚ) / 100000
  | 18 => (-8847 : ℚ) / 25000
  | 19 => (-29961 : ℚ) / 100000
  | 20 => (-1551 : ℚ) / 6250
  | 21 => (-19923 : ℚ) / 100000
  | 22 => (-763 : ℚ) / 5000
  | 23 => (-2161 : ℚ) / 20000
  | 24 => (-3271 : ℚ) / 50000
  | 25 => (-2453 : ℚ) / 100000
  | 26 => (59 : ℚ) / 4000
  | 27 => (5253 : ℚ) / 100000
  | 28 => (8893 : ℚ) / 100000
  | 29 => (2481 : ℚ) / 20000
  | 30 => (15797 : ℚ) / 100000
  | 31 => (9539 : ℚ) / 50000
  | 32 => (22253 : ℚ) / 100000
  | 33 => (25331 : ℚ) / 100000
  | 34 => (7079 : ℚ) / 25000
  | 35 => (15607 : ℚ) / 50000
  | 36 => (3403 : ℚ) / 10000
  | 37 => (36769 : ℚ) / 100000
  | 38 => (19717 : ℚ) / 50000
  | 39 => (4203 : ℚ) / 10000
  | 40 => (557 : ℚ) / 1250
  | 41 => (47027 : ℚ) / 100000
  | 42 => (24717 : ℚ) / 50000
  | 43 => (6473 : ℚ) / 12500
  | 44 => (338 : ℚ) / 625
  | 45 => (14081 : ℚ) / 25000
  | 46 => (29259 : ℚ) / 50000
  | 47 => (12133 : ℚ) / 20000
  | 48 => (31383 : ℚ) / 50000
  | 49 => (8103 : ℚ) / 12500
  | 50 => (1671 : ℚ) / 2500
  | 51 => (4301 : ℚ) / 6250
  | 52 => (70753 : ℚ) / 100000
  | 53 => (72653 : ℚ) / 100000
  | 54 => (37259 : ℚ) / 50000
  | 55 => (76347 : ℚ) / 100000
  | 56 => (2442 : ℚ) / 3125
  | 57 => (79909 : ℚ) / 100000
  | 58 => (40821 : ℚ) / 50000
  | 59 => (41673 : ℚ) / 50000
  | 60 => (85021 : ℚ) / 100000
  | 61 => (21667 : ℚ) / 25000
  | 62 => (2759 : ℚ) / 3125
  | 63 => (44941 : ℚ) / 50000
  | 64 => (1829 : ℚ) / 2000
  | _ => 0

end tables


/-! ## The nodes, the cells and the bathtub -/

section nodes
open RH.Thesis

theorem band_node_op {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) {a T Λ θ : ℚ} {M : ℕ}
    (hsupp : ∀ w, (a : ℝ) < |w| → h w = 0)
    (hchk : nodeCheck a T Λ M = true) (hnum : nodeNum a T Λ θ M = true) :
    ∫ τ in Ioc 0 (T : ℝ), cosTransform h τ ^ 2 ≤ (θ : ℝ) * (π * ∫ w, h w ^ 2) := by
  unfold nodeNum at hnum
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnum
  obtain ⟨⟨⟨⟨⟨hΛ, ha⟩, hT⟩, haT⟩, hr⟩, hθ⟩ := hnum
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hTR : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hΛR : (0 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛ
  have haTR : (a : ℝ) * (T : ℝ) ≤ (M : ℝ) := by exact_mod_cast haT
  have hrR : 2 * (((a : ℝ) * (T : ℝ)) ^ (2 * M) / ((2 * M).factorial : ℝ)) ≤ 1 := by exact_mod_cast hr
  have hθR : (Λ : ℝ) + 6 * (a : ℝ) * (T : ℝ) * (2 * (((a : ℝ) * (T : ℝ)) ^ (2 * M) / ((2 * M).factorial : ℝ)))
      ≤ (θ : ℝ) * (31415 / 10000) := by
    have := (Rat.cast_le (K := ℝ)).mpr hθ
    push_cast at this
    linarith
  have hq := qform_le_of_nodeCheck (h := h) haR hΛR hh.smooth.continuous hchk
  have hcore := band_core_op (M := M) (a := (a : ℝ)) (T := (T : ℝ)) haR hTR hh.smooth.continuous hsupp haTR hrR
    (integrable_cosTransform_sq hh).integrableOn (s := (Λ : ℝ)) hΛR hq
  refine hcore.trans ?_
  have hν : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hθ0 : (0 : ℝ) ≤ θ := by
    have h0 : (0 : ℝ) ≤ (Λ : ℝ) + 6 * (a : ℝ) * (T : ℝ) * (2 * (((a : ℝ) * (T : ℝ)) ^ (2 * M) / ((2 * M).factorial : ℝ))) := by
      positivity
    have : (0 : ℝ) ≤ (θ : ℝ) * (31415 / 10000) := h0.trans hθR
    nlinarith
  calc (∫ w, h w ^ 2) * ((Λ : ℝ) + 6 * (a : ℝ) * (T : ℝ) * (2 * (((a : ℝ) * (T : ℝ)) ^ (2 * M) / ((2 * M).factorial : ℝ))))
      ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * 3.1415) := by
        apply mul_le_mul_of_nonneg_left _ hν
        calc _ ≤ (θ : ℝ) * (31415 / 10000) := hθR
          _ = (θ : ℝ) * 3.1415 := by norm_num
    _ ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * π) := by
        apply mul_le_mul_of_nonneg_left _ hν
        exact mul_le_mul_of_nonneg_left hπ hθ0
    _ = (θ : ℝ) * (π * ∫ w, h w ^ 2) := by ring

/-- Every node `1 ≤ j ≤ 64` passes the kernel certificate. -/
theorem all_nodes : ∀ j : ℕ, j < 65 → 1 ≤ j →
    (nodeCheck aQ ((j : ℚ) * (1 / 4)) (Ltab j) (Mtab j) &&
      nodeNum aQ ((j : ℚ) * (1 / 4)) (Ltab j) (thtab j) (Mtab j)) = true := by
  decide +kernel

theorem band64 {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hsupp : ∀ w, (aQ : ℝ) < |w| → h w = 0)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 64) :
    ∫ τ in Ioc 0 ((j : ℝ) * (1 / 4)), cosTransform h τ ^ 2 ≤ (thtab j : ℝ) * (π * ∫ w, h w ^ 2) := by
  have := all_nodes j (by omega) h1
  simp only [Bool.and_eq_true] at this
  have key := band_node_op hh hsupp this.1 this.2
  simpa using key

/-! ### Lower bounds for `k(j/4)` -/

lemma cast_sumKq (N : ℕ) (τ : ℚ) : ((sumKq N τ : ℚ) : ℝ) = ∑ n ∈ Finset.range N, termK n (τ : ℝ) := by
  unfold sumKq termKq termK
  push_cast
  rfl

theorem kap_check : ∀ j : ℕ, j < 65 → kaptab j ≤ -539 / 100 + sumKq 120 ((j : ℚ) * (1 / 4)) := by
  decide +kernel

theorem kappa_le (j : ℕ) (hj : j ≤ 64) : (kaptab j : ℝ) ≤ archKernel ((j : ℝ) * (1 / 4)) := by
  have h0 := archKernel_zero_gt2
  have h1 := archKernel_ge_partial ((j : ℝ) * (1 / 4)) 120
  have key := kap_check j (by omega)
  have key2 : ((kaptab j : ℚ) : ℝ) ≤ ((-539 / 100 + sumKq 120 ((j : ℚ) * (1 / 4)) : ℚ) : ℝ) := by
    exact_mod_cast key
  have e := cast_sumKq 120 ((j : ℚ) * (1 / 4))
  push_cast at key2 e
  rw [e] at key2
  norm_num at key2 h0
  linarith

lemma cell_gen {κ t u τ : ℝ} (ht : 0 ≤ t) (hk : κ ≤ archKernel t) (h1 : t ≤ τ) (h2 : τ ≤ u) :
    (if κ < 0 then (u ^ 2 + 1 / 4) ^ 2 * κ else (t ^ 2 + 1 / 4) ^ 2 * κ)
      ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk' : κ ≤ archKernel τ := hk.trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ (u ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ u ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc (u ^ 2 + 1 / 4) ^ 2 * κ ≤ (τ ^ 2 + 1 / 4) ^ 2 * κ := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk' (by positivity)
  · have hP : (t ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : t ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : t ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk' (not_lt.mp hneg) (by positivity)

/-- The step values (rational). -/
def phiQ (j : ℕ) : ℚ :=
  if kaptab j < 0 then ((((j : ℚ) + 1) / 4) ^ 2 + 1 / 4) ^ 2 * kaptab j
  else (((j : ℚ) / 4) ^ 2 + 1 / 4) ^ 2 * kaptab j

theorem cell64 {j : ℕ} (hj : j ≤ 64) {τ : ℝ} (h1 : (j : ℝ) * (1 / 4) ≤ τ) (h2 : τ ≤ ((j : ℝ) + 1) * (1 / 4)) :
    (phiQ j : ℝ) ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have := cell_gen (κ := (kaptab j : ℝ)) (t := (j : ℝ) * (1 / 4)) (u := ((j : ℝ) + 1) * (1 / 4)) (τ := τ)
    (by positivity) (kappa_le j hj) h1 h2
  convert this using 1
  unfold phiQ
  by_cases hk : kaptab j < 0
  · have hk' : (kaptab j : ℝ) < 0 := by exact_mod_cast hk
    rw [if_pos hk, if_pos hk']; push_cast; ring
  · have hk' : ¬ (kaptab j : ℝ) < 0 := by exact_mod_cast hk
    rw [if_neg hk, if_neg hk']; push_cast; ring

theorem tail64 {τ : ℝ} (h : (16 : ℝ) < τ) : (phiQ 64 : ℝ) ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hneg : ¬ (kaptab 64 : ℝ) < 0 := by norm_num [kaptab]
  have hneg' : ¬ kaptab 64 < 0 := by norm_num [kaptab]
  have := cell_gen (κ := (kaptab 64 : ℝ)) (t := ((64 : ℕ) : ℝ) * (1 / 4)) (u := τ) (τ := τ) (by positivity)
    (kappa_le 64 le_rfl) (by norm_num; linarith) le_rfl
  rw [if_neg hneg] at this
  unfold phiQ
  rw [if_neg hneg']
  push_cast at this ⊢
  convert this using 2
  norm_num

theorem numeric_cert64 :
    0 ≤ phiQ 64 + ∑ i ∈ Finset.range 64, min 0 (phiQ i - phiQ (i + 1)) * thtab (i + 1) := by
  decide +kernel

end nodes

/-! ## Assembly: photon-free positivity at every level `1 < x ≤ 2` -/

section final
open RH.Thesis

/-- A window at level `y > 1` has vanishing autocorrelation at the endpoint `log y`. -/
theorem autocorr_endpoint_zero {y : ℝ} (hy : 1 < y) {g : ℝ → ℝ} (hg : IsWindow y g) :
    autocorr g (Real.log y) = 0 := by
  unfold autocorr
  apply integral_eq_zero_of_ae
  have hne : ∀ᵐ w : ℝ ∂volume, w ≠ -(Real.log y / 2) := by
    have : (volume : Measure ℝ) {w : ℝ | w = -(Real.log y / 2)} = 0 := by
      simp
    simp [ae_iff]
  filter_upwards [hne] with w hw
  have hlog : 0 < Real.log y := Real.log_pos hy
  by_cases h1 : Real.log y / 2 < |w|
  · simp [hg.support w h1]
  · have h2 : |w| ≤ Real.log y / 2 := not_lt.mp h1
    have hw' : w + Real.log y ≠ Real.log y / 2 := by
      intro h; apply hw; linarith
    have h3 : Real.log y / 2 < |w + Real.log y| := by
      rcases abs_le.mp h2 with ⟨a, b⟩
      have : -(Real.log y / 2) < w := lt_of_le_of_ne a (Ne.symm hw)
      rw [abs_of_pos (by linarith)]
      linarith
    simp [hg.support _ h3]

lemma isWindow_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y g where
  smooth := hg.smooth
  even := hg.even
  support := fun w hw => hg.support w (lt_of_le_of_lt
    (by have := Real.log_le_log (by linarith) hxy; linarith) hw)

/-- Below and at level `2` the prime comb of a window vanishes. -/
theorem primeComb_eq_zero_of_le_two {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) (g : ℝ → ℝ) (hg : IsWindow x g) :
    primeComb x g = 0 := by
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · exact RH.Thesis.CC.primeComb_eq_zero_of_lt_two hx hlt g
  · subst heq
    have hz := autocorr_endpoint_zero (y := 2) hx hg
    unfold primeComb
    have e : ⌊(2 : ℝ)⌋₊ = 2 := by
      have := Nat.floor_natCast (R := ℝ) 2
      simpa using this
    rw [e]
    simp [Finset.sum_Icc_succ_top, hz]

/-- Archimedean positivity at levels `log x ≤ 0.694` (`x ≤ 2`) from the proved band bounds. -/
theorem arch_nonneg_Q_two {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hsupp : ∀ w, (aQ : ℝ) < |w| → h w = 0) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  have hsq := integrable_cosTransform_sq hh
  have hcb := RH.Thesis.CC.cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1 / 4) (T := π * ∫ w, h w ^ 2) (by norm_num) 64
    (fun j => (phiQ j : ℝ)) (fun j => (thtab j : ℝ))
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (RH.Thesis.CC.plancherel_window hh)
    (by
      intro j hj τ hτ
      apply cell64 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail64
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      exact band64 hh hsupp j h1 h2)
  have hM0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hT0 : 0 ≤ π * ∫ w, h w ^ 2 := mul_nonneg Real.pi_pos.le hM0
  have hcert : (0 : ℝ) ≤ (phiQ 64 : ℝ) + ∑ i ∈ Finset.range 64, min 0 ((phiQ i : ℝ) - phiQ (i + 1)) * (thtab (i + 1) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr numeric_cert64
    push_cast at this
    simpa using this
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hcb
  have : (phiQ 64 : ℝ) * (π * ∫ w, h w ^ 2)
      + (∑ i ∈ Finset.range 64, min 0 ((phiQ i : ℝ) - phiQ (i + 1)) * (thtab (i + 1) : ℝ)) * (π * ∫ w, h w ^ 2)
      = ((phiQ 64 : ℝ) + ∑ i ∈ Finset.range 64, min 0 ((phiQ i : ℝ) - phiQ (i + 1)) * (thtab (i + 1) : ℝ)) * (π * ∫ w, h w ^ 2) := by
    ring
  rw [this]
  exact mul_nonneg hcert hT0

/-- **Photon-free positivity at every level `1 < x ≤ 2`.** -/
theorem photonFree_le_two : ∀ x : ℝ, 1 < x → x ≤ 2 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro x hx hx2 g hg hM
  have hlog : Real.log x ≤ 0.694 := by
    have h1 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2
    have h2 := Real.log_two_lt_d9
    norm_num at h2 ⊢
    linarith
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hcs τ
  have hsupp : ∀ w, (aQ : ℝ) < |w| → h w = 0 := by
    intro w hw
    apply hh.support w
    have : (aQ : ℝ) = 0.347 := by unfold aQ; push_cast; norm_num
    rw [this] at hw
    linarith
  have harch := arch_nonneg_Q_two hh hsupp
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  unfold weilForm
  rw [hM, primeComb_eq_zero_of_le_two hx hx2 g hg, e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end final

end RH.Stitch.B2

namespace RH.Stitch.TransferStep

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- (2) Adding the level `n + 1` adds only the term `n + 1`, which vanishes on a window of level `n + 1`. -/
theorem weilForm_succ_eq {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    weilForm ((n : ℝ) + 1) g = weilForm (n : ℝ) g := by
  have hy : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hz := RH.Stitch.B2.autocorr_endpoint_zero hy hg
  unfold weilForm primeComb
  have e1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
    have := Nat.floor_natCast (R := ℝ) (n + 1)
    simpa using this
  have e2 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [e1, e2, Finset.sum_Icc_succ_top (by omega)]
  have : autocorr g (Real.log ((n + 1 : ℕ) : ℝ)) = 0 := by
    simpa using hz
  rw [this]
  simp

/-- (3) **The one hole.** The form with primes `≤ n` stays nonnegative on pole-free windows of the wider level `n + 1`.
This is photon-free positivity at level `n + 1` (`widen_core_iff`), hence RH (`photonFree_iff_rh`). -/
theorem widen_core (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g := by
  sorry

/-- (4) One integer step. -/
theorem step_succ (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by
  intro g hg hM
  rw [weilForm_succ_eq hn hg]
  exact widen_core n hn h g hg hM

/-- (5) The real-variable `transfer_step`, sorry-free except through `widen_core`. -/
theorem transfer_step_of_core : ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x →
    ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y := by
  intro x hx hPF y hxy hyx
  set m : ℕ := ⌊x⌋₊ with hm
  have hm2 : 2 ≤ m := by
    have := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ x by simpa using hx)
    exact this
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h0 : RH.Thesis.Transfer.PFLevel (m : ℝ) :=
    RH.Thesis.Transfer.pfLevel_mono (by linarith) hmx hPF
  have h1 : RH.Thesis.Transfer.PFLevel ((m : ℝ) + 1) := step_succ m hm2 h0
  have h2 : RH.Thesis.Transfer.PFLevel (((m + 1 : ℕ) : ℝ) + 1) :=
    step_succ (m + 1) (by omega) (by simpa using h1)
  have h2' : RH.Thesis.Transfer.PFLevel ((m : ℝ) + 2) := by
    have : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rwa [this] at h2
  exact RH.Thesis.Transfer.pfLevel_mono (by linarith) (by linarith) h2'

/-- (6) Converse: the step at the integers `x = n`, `y = n + 1` gives `widen_core`. -/
theorem widen_core_of_step
    (hstep : ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x →
      ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
        0 ≤ RH.Thesis.weilForm (n : ℝ) g := by
  intro n hn h g hg hM
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := hstep n hn' h ((n : ℝ) + 1) (by linarith) le_rfl g hg hM
  rw [weilForm_succ_eq hn hg] at this
  exact this

/-- (7a) If `Λ (n+1) = 0` the comb does not change for any `g`. -/
theorem weilForm_succ_eq_of_vonMangoldt_zero {n : ℕ} (hΛ : Λ (n + 1) = 0) (g : ℝ → ℝ) :
    weilForm ((n : ℝ) + 1) g = weilForm (n : ℝ) g := by
  unfold weilForm primeComb
  have e1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
    have := Nat.floor_natCast (R := ℝ) (n + 1)
    simpa using this
  have e2 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [e1, e2, Finset.sum_Icc_succ_top (by omega), hΛ]
  simp

/-- (7b) `widen_core` is equivalent to `PFLevel (n+1)` given `PFLevel n`'s window data: the core is exactly
photon-free positivity at level `n + 1`. -/
theorem widen_core_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by
  constructor
  · intro H g hg hM
    rw [weilForm_succ_eq hn hg]; exact H g hg hM
  · intro H g hg hM
    rw [← weilForm_succ_eq hn hg]; exact H g hg hM


end RH.Stitch.TransferStep

namespace RH.Stitch

open RH.Thesis

/-- The base case, now proved on all of `1 < x ≤ 2` (was the hole `base_gap` for `17/10 < x ≤ 2`). -/
theorem base : ∀ x : ℝ, 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x :=
  fun x hx hx2 g hg hM => RH.Stitch.B2.photonFree_le_two x hx hx2 g hg hM

/-- The transfer step (RH-strength), sorry-free except through `widen_core`. -/
theorem transfer_step : ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x →
    ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y :=
  RH.Stitch.TransferStep.transfer_step_of_core

/-- **RH, stitched.** Sealed reductions, the proved base case, and the single hole `widen_core`. -/
theorem riemann_hypothesis_stitched : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero
    (RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer base transfer_step)

end RH.Stitch

#print axioms RH.Stitch.B2.photonFree_le_two
#print axioms RH.Stitch.TransferStep.transfer_step_of_core
#print axioms RH.Stitch.riemann_hypothesis_stitched
