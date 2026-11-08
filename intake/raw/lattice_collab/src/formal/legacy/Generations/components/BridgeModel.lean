import Mathlib

/-!
# The two-cusp bridge model (V62)

Near a close pair of zeros the critical trail's velocity is `≈ e^{-iκt} c (t² - a²)`. In `x = κt`, `A = κa`, the model
trail is `P_A(x) = ∫₀ˣ e^{-is}(s² - A²) ds`.

* `bridgeTrail_eq`: `P_A(x) = e^{-ix}(i x² + 2x - i(2 + A²)) + i(2 + A²)`.
* `bridgeTrail_neg`: `P_A(-x) = -conj P_A(x)` (mirror symmetry across the short arch).
* `bridgeTrail_re`: `Re P_A(x) = (x² - 2 - A²) sin x + 2x cos x`; so `P_A(-x) = P_A(x)` iff `Re P_A(x) = 0`.
* `bridge_iff`: for `0 < A < π/2`, the outer branches cross symmetrically over the short arch (`x ∈ (0, π]`) iff
  `A² < π²/4 - 2`; then there are two such crossings, one in `(A, π/2)` and one in `(π/2, π)`. In normalized gap
  `g = 2A/π` the threshold is `g < √(1 - 8/π²) ≈ 0.4352`.
-/

open Complex Real Set

namespace Generations

/-- The two-cusp model trail. -/
noncomputable def bridgeTrail (A x : ℝ) : ℂ := ∫ s in (0 : ℝ)..x, exp (-(s : ℂ) * I) * ((s : ℂ) ^ 2 - (A : ℂ) ^ 2)

lemma bridge_hasDerivAt (A s : ℝ) :
    HasDerivAt (fun s : ℝ => exp (-(s : ℂ) * I) * (I * (s : ℂ) ^ 2 + 2 * s - I * (2 + (A : ℂ) ^ 2)))
      (exp (-(s : ℂ) * I) * ((s : ℂ) ^ 2 - (A : ℂ) ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have he : HasDerivAt (fun s : ℝ => exp (-(s : ℂ) * I)) (exp (-(s : ℂ) * I) * (-1 * I)) s :=
    ((h1.neg.mul_const I)).cexp
  have hq : HasDerivAt (fun s : ℝ => I * (s : ℂ) ^ 2 + 2 * s - I * (2 + (A : ℂ) ^ 2))
      (I * (2 * (s : ℂ)) + 2) s := by
    have := (((h1.pow 2).const_mul I).add (h1.const_mul 2)).sub_const (I * (2 + (A : ℂ) ^ 2))
    convert this using 1
    push_cast; ring
  convert he.mul hq using 1
  ring_nf
  rw [I_sq]
  ring

/-- **Closed form of the model trail.** -/
theorem bridgeTrail_eq (A x : ℝ) :
    bridgeTrail A x = exp (-(x : ℂ) * I) * (I * (x : ℂ) ^ 2 + 2 * x - I * (2 + (A : ℂ) ^ 2)) +
      I * (2 + (A : ℂ) ^ 2) := by
  unfold bridgeTrail
  have hc : Continuous fun s : ℝ => exp (-(s : ℂ) * I) * ((s : ℂ) ^ 2 - (A : ℂ) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => bridge_hasDerivAt A s) (hc.intervalIntegrable _ _)]
  simp

/-- **Real part of the model trail.** -/
theorem bridgeTrail_re (A x : ℝ) :
    (bridgeTrail A x).re = (x ^ 2 - 2 - A ^ 2) * Real.sin x + 2 * x * Real.cos x := by
  rw [bridgeTrail_eq]
  have e : exp (-(x : ℂ) * I) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
    rw [show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [e]
  simp [Complex.mul_re, Complex.mul_im, pow_two, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

/-- **Mirror symmetry** across the short arch. -/
theorem bridgeTrail_neg (A x : ℝ) : bridgeTrail A (-x) = -(starRingEnd ℂ) (bridgeTrail A x) := by
  rw [bridgeTrail_eq, bridgeTrail_eq]
  simp only [map_add, map_mul, map_sub, Complex.conj_I, map_pow, Complex.conj_ofReal, map_ofNat]
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- The outer branches meet at mirror points iff the real part vanishes. -/
theorem bridgeTrail_cross_iff (A x : ℝ) : bridgeTrail A (-x) = bridgeTrail A x ↔ (bridgeTrail A x).re = 0 := by
  rw [bridgeTrail_neg]
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]

/-- The real part as a real function, and its derivative `(x² - A²) cos x`. -/
noncomputable def bridgeRe (A x : ℝ) : ℝ := (x ^ 2 - 2 - A ^ 2) * Real.sin x + 2 * x * Real.cos x

lemma bridgeRe_hasDerivAt (A x : ℝ) : HasDerivAt (bridgeRe A) ((x ^ 2 - A ^ 2) * Real.cos x) x := by
  have h := ((((hasDerivAt_id x).pow 2).sub_const 2).sub_const (A ^ 2)).mul (Real.hasDerivAt_sin x) |>.add
    (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_cos x))
  unfold bridgeRe
  convert h using 1
  simp
  ring

lemma bridgeRe_cont (A : ℝ) : Continuous (bridgeRe A) := by unfold bridgeRe; fun_prop

lemma bridgeRe_zero (A : ℝ) : bridgeRe A 0 = 0 := by simp [bridgeRe]

lemma bridgeRe_pi (A : ℝ) : bridgeRe A π = -2 * π := by simp [bridgeRe]

lemma bridgeRe_half_pi (A : ℝ) : bridgeRe A (π / 2) = π ^ 2 / 4 - 2 - A ^ 2 := by
  simp [bridgeRe]; ring

/-- At the cusp: `Re P_A(A) = 2(A cos A - sin A) < 0` for `0 < A < π/2`. -/
lemma bridgeRe_at_A_neg {A : ℝ} (hA : 0 < A) (hA2 : A < π / 2) : bridgeRe A A < 0 := by
  have hc : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith, hA2⟩
  have ht : A < Real.tan A := Real.lt_tan hA hA2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  simp only [bridgeRe]
  nlinarith

/-- `Re P_A` decreases on `[0, A]`, increases on `[A, π/2]`, decreases on `[π/2, π]`. -/
lemma bridgeRe_anti_0A {A : ℝ} (hA : 0 < A) (hA2 : A < π / 2) : AntitoneOn (bridgeRe A) (Icc 0 A) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 A) (bridgeRe_cont A).continuousOn
    (fun x _ => (bridgeRe_hasDerivAt A x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(bridgeRe_hasDerivAt A x).deriv]
  have hc : 0 ≤ Real.cos x := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).le
  have : x ^ 2 - A ^ 2 ≤ 0 := by nlinarith [hx.1, hx.2]
  exact mul_nonpos_of_nonpos_of_nonneg this hc

lemma bridgeRe_mono_A {A : ℝ} (hA : 0 < A) (hA2 : A < π / 2) : MonotoneOn (bridgeRe A) (Icc A (π / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc A (π / 2)) (bridgeRe_cont A).continuousOn
    (fun x _ => (bridgeRe_hasDerivAt A x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(bridgeRe_hasDerivAt A x).deriv]
  have hc : 0 ≤ Real.cos x := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩).le
  have : 0 ≤ x ^ 2 - A ^ 2 := by nlinarith [hx.1]
  exact mul_nonneg this hc

lemma bridgeRe_anti_pi {A : ℝ} (hA : 0 < A) (hA2 : A < π / 2) : AntitoneOn (bridgeRe A) (Icc (π / 2) π) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc (π / 2) π) (bridgeRe_cont A).continuousOn
    (fun x _ => (bridgeRe_hasDerivAt A x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
  rw [interior_Icc] at hx
  rw [(bridgeRe_hasDerivAt A x).deriv]
  have hc : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2, Real.pi_pos])
  have : 0 ≤ x ^ 2 - A ^ 2 := by nlinarith [hx.1]
  exact mul_nonpos_of_nonneg_of_nonpos this hc

/-- **The bridge threshold of the two-cusp model.** For `0 < A < π/2`:
* if `A² < π²/4 - 2`, the outer branches cross at two mirror pairs, `x₁ ∈ (A, π/2)` and `x₂ ∈ (π/2, π)`;
* if `π²/4 - 2 < A²`, they never cross at mirror points `x ∈ (0, π]`. -/
theorem bridge_iff {A : ℝ} (hA : 0 < A) (hA2 : A < π / 2) :
    (A ^ 2 < π ^ 2 / 4 - 2 → ∃ x₁ x₂ : ℝ, A < x₁ ∧ x₁ < π / 2 ∧ π / 2 < x₂ ∧ x₂ < π ∧
      bridgeTrail A (-x₁) = bridgeTrail A x₁ ∧ bridgeTrail A (-x₂) = bridgeTrail A x₂) ∧
    (π ^ 2 / 4 - 2 < A ^ 2 → ∀ x : ℝ, 0 < x → x ≤ π → bridgeTrail A (-x) ≠ bridgeTrail A x) := by
  have hre : ∀ x, (bridgeTrail A x).re = bridgeRe A x := fun x => bridgeTrail_re A x
  have hfA := bridgeRe_at_A_neg hA hA2
  have hfπ : bridgeRe A π < 0 := by rw [bridgeRe_pi]; linarith [Real.pi_pos]
  have hAπ : A ≤ π / 2 := hA2.le
  constructor
  · intro hlt
    have hfm : 0 < bridgeRe A (π / 2) := by rw [bridgeRe_half_pi]; linarith
    obtain ⟨x₁, hx₁, h₁⟩ := intermediate_value_Ioo hAπ (bridgeRe_cont A).continuousOn ⟨hfA, hfm⟩
    obtain ⟨x₂, hx₂, h₂⟩ := intermediate_value_Ioo' (by linarith [Real.pi_pos] : π / 2 ≤ π)
      (bridgeRe_cont A).continuousOn ⟨hfπ, hfm⟩
    refine ⟨x₁, x₂, hx₁.1, hx₁.2, hx₂.1, hx₂.2, ?_, ?_⟩
    · rw [bridgeTrail_cross_iff, hre]; exact h₁
    · rw [bridgeTrail_cross_iff, hre]; exact h₂
  · intro hgt x hx0 hxπ hcross
    rw [bridgeTrail_cross_iff, hre] at hcross
    have hfm : bridgeRe A (π / 2) < 0 := by rw [bridgeRe_half_pi]; linarith
    rcases le_total x A with h | h
    · have := bridgeRe_anti_0A hA hA2 ⟨le_refl 0, hA.le⟩ ⟨hx0.le, h⟩ hx0.le
      rw [bridgeRe_zero] at this
      -- strictness: on (0, A] the function is ≤ 0; equality at x would force it to vanish on [0, x]
      have hstrict : bridgeRe A x < 0 := by
        by_contra hnn
        push_neg at hnn
        have hzero : bridgeRe A x = 0 := le_antisymm this hnn
        -- the derivative is negative on (0, A), so the function is strictly decreasing there
        have hsa : StrictAntiOn (bridgeRe A) (Icc 0 A) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc 0 A) (bridgeRe_cont A).continuousOn (fun y hy => ?_)
          rw [interior_Icc] at hy
          rw [(bridgeRe_hasDerivAt A y).deriv]
          have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have : y ^ 2 - A ^ 2 < 0 := by nlinarith [hy.1, hy.2]
          exact mul_neg_of_neg_of_pos this hc
        have := hsa ⟨le_refl 0, hA.le⟩ ⟨hx0.le, h⟩ hx0
        rw [bridgeRe_zero] at this
        linarith
      linarith
    · rcases le_total x (π / 2) with h' | h'
      · have := bridgeRe_mono_A hA hA2 ⟨h, h'⟩ ⟨hAπ, le_rfl⟩ h'
        linarith
      · have := bridgeRe_anti_pi hA hA2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h', hxπ⟩ h'
        linarith

end Generations
