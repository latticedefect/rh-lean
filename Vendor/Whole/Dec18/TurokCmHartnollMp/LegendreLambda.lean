import Mathlib
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# Legendre's modular function `λ = θ₂⁴/θ₃⁴` and Turok's modulus at the two corners

`θ₃(τ) = θ₂(0, τ)`, `θ₄(τ) = θ₂(½, τ)`, `θ₂(τ) = e^{πiτ/4} θ₂(τ/2, τ)` from Mathlib's `jacobiTheta₂`, and
`λ = θ₂⁴/θ₃⁴`. Jacobi's `θ₃⁴ = θ₂⁴ + θ₄⁴` holds on the upper half plane (from the tree's identity on the
imaginary axis, `RH.HawkingPage.jacobi_theta_identity`, by the identity theorem). With the transformations under
`τ ↦ τ + 1` and `τ ↦ −1/τ`, `λ(i) = ½` and `λ(e^{iπ/3})` is a root of `m² − m + 1`. So Turok's modulus `m = λ(τ)`
gives `x = 9/2`, `j = 1728` at the corner `i` and `x = 3`, `j = 0` at the corner `e^{iπ/3}`: the Legendre modulus of
the billiard's two corners is Turok's two special cosmologies.
-/

namespace RH.LegendreLambda

open Complex Real HurwitzZeta

/-- `θ₃(τ) = Σ e^{πin²τ}`. -/
noncomputable def th3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ

/-- `θ₄(τ) = Σ (−1)ⁿ e^{πin²τ}`. -/
noncomputable def th4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ

/-- `θ₂(τ) = Σ e^{πi(n + ½)²τ}`. -/
noncomputable def th2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

/-- Legendre's modular function `λ = θ₂⁴/θ₃⁴`. -/
noncomputable def lam (τ : ℂ) : ℂ := th2 τ ^ 4 / th3 τ ^ 4

/-- The corner `e^{iπ/3} = (1 + i√3)/2`. -/
noncomputable def τ₀ : ℂ := ⟨1 / 2, √3 / 2⟩

/-! ## 1. On the imaginary axis: the tree's kernels -/

theorem th3_axis (t : ℝ) : th3 (I * t) = (evenKernel 0 t : ℂ) := by
  rw [evenKernel_eq_cosKernel_of_zero, ← QuotientAddGroup.mk_zero, cosKernel_def, th3]
  simp

theorem th4_axis (t : ℝ) : th4 (I * t) = (cosKernel ((1 / 2 : ℝ) : UnitAddCircle) t : ℂ) := by
  rw [cosKernel_def, th4]
  push_cast
  rfl

theorem th2_axis (t : ℝ) : th2 (I * t) = (evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t : ℂ) := by
  rw [evenKernel_def, th2]
  push_cast
  congr 1
  · congr 1
    ring_nf
    rw [I_sq]
    ring
  · congr 1
    ring

/-- Jacobi's identity on the imaginary axis (the tree's `jacobi_theta_identity`). -/
theorem jacobi_axis {t : ℝ} (ht : 0 < t) : th3 (I * t) ^ 4 = th2 (I * t) ^ 4 + th4 (I * t) ^ 4 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (RH.HawkingPage.jacobi_theta_identity ht)
  simp only [ofReal_sub, ofReal_pow] at h
  rw [th3_axis, th2_axis, th4_axis]
  linear_combination h

/-! ## 2. Jacobi's identity on the upper half plane -/

/-- **Jacobi's identity** `θ₃⁴ = θ₂⁴ + θ₄⁴` for every `τ` with `Im τ > 0`. -/
lemma differentiableAt_th2 {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ th2 τ := by
  have h1 : DifferentiableAt ℂ (fun τ : ℂ => jacobiTheta₂ (τ / 2) τ) τ := by
    have := (hasFDerivAt_jacobiTheta₂ (τ / 2) hτ).differentiableAt
    have hp : DifferentiableAt ℂ (fun τ : ℂ => (τ / 2, τ)) τ := by fun_prop
    exact DifferentiableAt.comp (f := fun τ : ℂ => (τ / 2, τ)) τ this hp
  have h2 : DifferentiableAt ℂ (fun τ : ℂ => cexp (π * I * τ / 4)) τ := by fun_prop
  exact h2.mul h1

theorem jacobi {τ : ℂ} (hτ : 0 < τ.im) : th3 τ ^ 4 = th2 τ ^ 4 + th4 τ ^ 4 := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im} with hU
  set F : ℂ → ℂ := fun τ => th3 τ ^ 4 - th2 τ ^ 4 - th4 τ ^ 4 with hF
  have hUo : IsOpen U := continuous_im.isOpen_preimage _ isOpen_Ioi
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    have hz' : 0 < z.im := hz
    have d3 : DifferentiableAt ℂ th3 z := differentiableAt_jacobiTheta₂_snd 0 hz'
    have d4 : DifferentiableAt ℂ th4 z := differentiableAt_jacobiTheta₂_snd (1 / 2) hz'
    have d2 := differentiableAt_th2 hz'
    exact (((d3.pow 4).sub (d2.pow 4)).sub (d4.pow 4)).differentiableWithinAt
  have hIU : I ∈ U := by simp [hU]
  have hfreq : ∃ᶠ z in nhdsWithin I {I}ᶜ, F z = 0 := by
    have hg : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (nhdsWithin (1 : ℝ) {1}ᶜ) (nhdsWithin I {I}ᶜ) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (nhds (1 : ℝ)) (nhds (I * ((1 : ℝ) : ℂ))) :=
          ((continuous_const.mul continuous_ofReal).tendsto 1)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
        intro h
        apply ht
        have := congrArg Complex.im h
        simpa using this
    apply hg.frequently
    apply Filter.Eventually.frequently
    have hpos : ∀ᶠ t in nhdsWithin (1 : ℝ) {1}ᶜ, 0 < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
    filter_upwards [hpos] with t ht
    simp only [hF]
    rw [jacobi_axis ht]
    ring
  have := (hFd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hIU hfreq (show τ ∈ U from hτ)
  simp only [hF, Pi.zero_apply] at this
  linear_combination this

/-! ## 3. The translation `τ ↦ τ + 1` -/

/-- `θ(z, τ + 1) = θ(z + ½, τ)`. -/
lemma jacobiTheta₂_add_one_right (z τ : ℂ) : jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  unfold jacobiTheta₂
  refine tsum_congr (fun n ↦ ?_)
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  simp only [jacobiTheta₂_term]
  have hk' : (n : ℂ) * (n - 1) = k + k := by exact_mod_cast hk
  have : 2 * π * I * n * z + π * I * n ^ 2 * (τ + 1) =
      (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ) + k * (2 * π * I) := by
    linear_combination (π * I) * hk'
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem th3_add_one (τ : ℂ) : th3 (τ + 1) = th4 τ := by
  rw [th3, th4, jacobiTheta₂_add_one_right, zero_add]

theorem th4_add_one (τ : ℂ) : th4 (τ + 1) = th3 τ := by
  rw [th3, th4, jacobiTheta₂_add_one_right, add_halves, ← zero_add (1 : ℂ), jacobiTheta₂_add_left]

theorem th2_add_one (τ : ℂ) : th2 (τ + 1) = cexp (π * I / 4) * th2 τ := by
  rw [th2, th2, jacobiTheta₂_add_one_right]
  have : (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 := by ring
  rw [this, jacobiTheta₂_add_left, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-! ## 4. The inversion `τ ↦ −1/τ` -/

lemma halfPow_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have h2 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [one_div]; exact cpow_ofNat_inv_pow _ 2
  rw [h] at h2
  have : τ = 0 := by
    have := h2.symm
    simp at this
    exact this
  rw [this] at hτ
  simp at hτ

lemma halfPow_pow_four {τ : ℂ} : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = (-I * τ) ^ 2 := by
  have h2 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [one_div]; exact cpow_ofNat_inv_pow _ 2
  calc ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = (((-I * τ) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by ring
    _ = (-I * τ) ^ 2 := by rw [h2]

theorem th3_inv {τ : ℂ} (hτ : 0 < τ.im) : th3 (-1 / τ) ^ 4 = (-I * τ) ^ 2 * th3 τ ^ 4 := by
  have h := jacobiTheta₂_functional_equation 0 τ
  have hs := halfPow_ne_zero hτ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one] at h
  have : th3 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * th3 τ := by
    rw [th3, th3, h, ← mul_assoc, mul_one_div_cancel hs, one_mul]
  rw [this, mul_pow, halfPow_pow_four]

theorem th2_inv {τ : ℂ} (hτ : 0 < τ.im) : th2 (-1 / τ) ^ 4 = (-I * τ) ^ 2 * th4 τ ^ 4 := by
  have h := jacobiTheta₂_functional_equation (1 / 2) τ
  have hs := halfPow_ne_zero hτ
  have : th2 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * th4 τ := by
    rw [th2, th4, h]
    have e1 : (-1 / τ) / 2 = -((1 / 2) / τ) := by ring
    have e2 : π * I * (-1 / τ) / 4 = -π * I * (1 / 2) ^ 2 / τ := by ring
    rw [e1, jacobiTheta₂_neg_left, e2, mul_assoc (1 / _), ← mul_assoc ((-I * τ) ^ (1 / 2 : ℂ)),
      mul_one_div_cancel hs, one_mul]
  rw [this, mul_pow, halfPow_pow_four]

/-! ## 5. Nonvanishing where it is used -/

/-- `θ₃ ≠ 0` once `Im τ ≥ ½` (Mathlib's `norm_jacobiTheta_sub_one_le`). -/
theorem th3_ne_zero {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) : th3 τ ≠ 0 := by
  have hτ0 : 0 < τ.im := by linarith
  have hb := norm_jacobiTheta_sub_one_le hτ0
  rw [jacobiTheta_eq_jacobiTheta₂] at hb
  set q := rexp (-π * τ.im) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq3 : q < 1 / 3 := by
    have h1 : q ≤ rexp (-(π / 2)) := by
      rw [hq]; apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
    have h2 : 3 < rexp (π / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := π / 2) (by positivity)
      nlinarith [Real.pi_gt_three]
    have h3 : rexp (-(π / 2)) < 1 / 3 := by
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hlt : ‖th3 τ - 1‖ < 1 := by
    refine lt_of_le_of_lt hb ?_
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  intro h0
  rw [h0] at hlt
  simp at hlt

theorem th4_ne_zero {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) : th4 τ ≠ 0 := by
  rw [← th3_add_one]
  apply th3_ne_zero
  simpa using hτ

/-! ## 6. `λ` under the two generators -/

lemma negI_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ≠ 0 := by
  refine mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ?_
  rintro rfl
  simp at hτ

/-- `λ(−1/τ) = 1 − λ(τ)`. -/
theorem lam_inv {τ : ℂ} (hτ : 0 < τ.im) (h3 : th3 τ ≠ 0) : lam (-1 / τ) = 1 - lam τ := by
  have hJ := jacobi hτ
  have hc : (-I * τ) ^ 2 ≠ 0 := pow_ne_zero _ (negI_mul_ne_zero hτ)
  have h34 : th3 τ ^ 4 ≠ 0 := pow_ne_zero _ h3
  rw [lam, lam, th2_inv hτ, th3_inv hτ, mul_div_mul_left _ _ hc, div_eq_iff h34, sub_mul,
    div_mul_cancel₀ _ h34]
  linear_combination -hJ

/-- `λ(τ + 1) = λ(τ)/(λ(τ) − 1)`. -/
theorem lam_add_one {τ : ℂ} (hτ : 0 < τ.im) (h3 : th3 τ ≠ 0) (h4 : th4 τ ≠ 0) :
    lam (τ + 1) = lam τ / (lam τ - 1) := by
  have hJ := jacobi hτ
  have he : cexp (π * I / 4) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (4 : ℂ) * (π * I / 4) = π * I by ring, Complex.exp_pi_mul_I]
  rw [lam, lam, th2_add_one, th3_add_one, mul_pow, he]
  have h34 : th3 τ ^ 4 ≠ 0 := pow_ne_zero _ h3
  have h44 : th4 τ ^ 4 ≠ 0 := pow_ne_zero _ h4
  have hden : th2 τ ^ 4 / th3 τ ^ 4 - 1 = -(th4 τ ^ 4 / th3 τ ^ 4) := by
    rw [div_sub_one h34, neg_div', div_left_inj' h34]
    linear_combination -hJ
  rw [hden, div_neg, div_div_div_cancel_right₀ h34]
  ring

/-! ## 7. The two corners -/

/-- **`λ(i) = ½`**. -/
theorem lam_I : lam I = 1 / 2 := by
  have hI : I = I * ((1 : ℝ) : ℂ) := by simp
  have h24 : th2 I = th4 I := by
    rw [hI, th2_axis, th4_axis, evenKernel_functional_equation]
    simp
  have hJ := jacobi (τ := I) (by simp)
  have h3 : th3 I ≠ 0 := th3_ne_zero (by simp; norm_num)
  rw [h24] at hJ
  have h44 : th4 I ^ 4 ≠ 0 := by
    intro h
    apply h3
    have : th3 I ^ 4 = 0 := by rw [hJ, h]; ring
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have h4 : th4 I ≠ 0 := fun h => h44 (by rw [h]; ring)
  rw [lam, h24, hJ]
  field_simp
  ring

/-- **`λ(e^{iπ/3})² − λ(e^{iπ/3}) + 1 = 0`**. -/
theorem lam_τ₀ : lam τ₀ ^ 2 - lam τ₀ + 1 = 0 := by
  have him : τ₀.im = √3 / 2 := rfl
  have hs3 : 1 / 2 ≤ √3 / 2 := by
    have : (1 : ℝ) ≤ √3 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hpos : 0 < √3 / 2 := by positivity
  set τ₁ := τ₀ - 1 with hτ₁
  have h1im : τ₁.im = √3 / 2 := by simp [hτ₁, him]
  have hτ₀ne : τ₀ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [him] at this
    simp at this
  have hinv : -1 / τ₀ = τ₁ := by
    rw [div_eq_iff hτ₀ne]
    apply Complex.ext
    · simp only [hτ₁, τ₀, neg_re, one_re, mul_re, sub_re, sub_im, one_im]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    · simp only [hτ₁, τ₀, neg_im, one_im, mul_im, sub_re, sub_im, one_re]
      ring
  have h3₀ : th3 τ₀ ≠ 0 := th3_ne_zero (by rw [him]; exact hs3)
  have h4₀ : th4 τ₀ ≠ 0 := th4_ne_zero (by rw [him]; exact hs3)
  have h3₁ : th3 τ₁ ≠ 0 := th3_ne_zero (by rw [h1im]; exact hs3)
  have h4₁ : th4 τ₁ ≠ 0 := th4_ne_zero (by rw [h1im]; exact hs3)
  have hA := lam_inv (by rw [him]; exact hpos) h3₀
  rw [hinv] at hA
  have hB := lam_add_one (τ := τ₁) (by rw [h1im]; exact hpos) h3₁ h4₁
  rw [hτ₁, sub_add_cancel, ← hτ₁, hA] at hB
  have h2₁ : th2 τ₁ ^ 4 ≠ 0 := by
    rw [← hinv, th2_inv (by rw [him]; exact hpos)]
    exact mul_ne_zero (pow_ne_zero _ (negI_mul_ne_zero (by rw [him]; exact hpos))) (pow_ne_zero _ h4₀)
  have h2₀ : th2 τ₀ ≠ 0 := by
    have : th2 τ₀ = cexp (π * I / 4) * th2 τ₁ := by
      rw [← th2_add_one, hτ₁, sub_add_cancel]
    rw [this]
    exact mul_ne_zero (Complex.exp_ne_zero _) (fun h => h2₁ (by rw [h]; ring))
  have hL : lam τ₀ ≠ 0 := div_ne_zero (pow_ne_zero _ h2₀) (pow_ne_zero _ h3₀)
  rw [show 1 - lam τ₀ - 1 = -lam τ₀ by ring, eq_div_iff (neg_ne_zero.mpr hL)] at hB
  linear_combination -hB

/-- `τ₀` is the point `1 + ρ` of Mathlib's upper half plane. -/
theorem τ₀_eq : τ₀ = 1 + (UpperHalfPlane.ρ : ℂ) := by
  apply Complex.ext <;> norm_num [τ₀, UpperHalfPlane.ρ]

/-- **The Legendre modulus of the corner `i` is Turok's flat-family second root**: `x = 9/2`, `j = 1728`. -/
theorem turok_corner_I : RH.CMCorners.turokX (lam I) = 9 / 2 ∧ RH.CMCorners.jTurok (RH.CMCorners.turokX (lam I)) = 1728 ∧
    RH.CMCorners.jLegendre (lam I) = 1728 := by
  rw [lam_I]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [RH.CMCorners.turokX, RH.CMCorners.jTurok, RH.CMCorners.jLegendre]

/-- **The Legendre modulus of the corner `e^{iπ/3}` is Turok's `x = 3` universe**: `j = 0`. -/
theorem turok_corner_τ₀ : RH.CMCorners.turokX (lam τ₀) = 3 ∧ RH.CMCorners.jTurok (RH.CMCorners.turokX (lam τ₀)) = 0 ∧
    RH.CMCorners.jLegendre (lam τ₀) = 0 := by
  have h := lam_τ₀
  have h0 : lam τ₀ ≠ 0 := by
    intro h0
    rw [h0] at h
    norm_num at h
  have hx : RH.CMCorners.turokX (lam τ₀) = 3 := RH.CMCorners.turokX_eq_three h0 h
  refine ⟨hx, ?_, ?_⟩
  · rw [hx]
    norm_num [RH.CMCorners.jTurok]
  · unfold RH.CMCorners.jLegendre
    rw [h]
    simp

end RH.LegendreLambda
