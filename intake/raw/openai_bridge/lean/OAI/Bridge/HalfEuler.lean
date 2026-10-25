import OAI.Bridge.LowContour
import OAI.NumberTheory.DirichletL.PrincipalSlotEstimate
import OAI.NumberTheory.DirichletL.Detector.EulerHolomorphic

/-!
# The ½ chain's Euler leaves: what holds at θ = ½ (2026-10-24)

OpenAI's local Euler factor is `unramifiedClosed = residualClosed / (1 − R)` (`LowContour.unramifiedClosed_mul_one_sub_R`),
with the motive coordinate `R = A·Q^{4 − 6x − 6z}`. At `Re x = ½`, `z = 1/6` it has `|R| = |A| ≤ 1`, so OpenAI's bounds
that need `‖R‖ ≤ ½` fail there, while the residual stays close to `1`.

* `residualClosed_bound_of_exponents` (**proved**): the residual's defect is at most `20 Q^{−τ}` once each of its ten
  monomials has exponent `≤ −τ` (the same ten monomials as `LowContour.residualClosed_low_bound`).
* `principalSlot_differentiableAt_strict` (**proved**): OpenAI's principal slot factor `principalSlot Q A η` is complex
  differentiable at every `s` with `Re s > ½` (`Q ≥ 480`). Its denominators are `1 − V`, `1 − D`, `1 − R` (nonzero,
  `‖R‖ ≤ Q^{3 − 6 Re s} < 1`) and `unramifiedClosed`, which is `residualClosed / (1 − R)` with `‖residualClosed − 1‖ ≤
  20/Q`. This replaces the ½ chain's leaf `principalSlot_differentiableAt_half`, which asked for `Re s ≥ ½`; its only
  consumer (`slotRatio_continuous_line_half`) is applied on lines `Re s = a` with `½ < a`.
* On the band `Re x ≥ 51/100` (**proved**): `coordR_band_lt_one`, `open_region_denominators_band`,
  `residualClosed_band_bound` (defect `20 Q^{−51/50}`, summable), `marked_bound_band` (`Q ≥ 2^20`). These are the true
  forms of the ½ chain's leaves `open_region_denominators_half` and `marked_bound_half`, which are false on `Re x ≥ ½`
  (`HalfEulerWalls`).
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Bridge.HalfEuler
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbeLocal SevenEighths.PrincipalSlotEstimate
open Bridge.LowContour

/-- **The residual's defect from its monomial exponents.** If each of the ten monomials of `residualClosed` has exponent
at most `−τ`, its defect is at most `20 Q^{−τ}`. -/
theorem residualClosed_bound_of_exponents (Q : ℝ) (A eta v x w z : ℂ) (τ : ℝ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (1 / 2 : ℝ) ≤ x.re) (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    (e1 : -6 * z.re - w.re ≤ -τ) (e2 : -x.re - 6 * z.re ≤ -τ) (e3 : -x.re - w.re ≤ -τ)
    (e5 : 1 - x.re - w.re - 6 * z.re ≤ -τ) (e8 : 4 - 6 * x.re - 6 * z.re - 2 * w.re ≤ -τ)
    (e9 : 3 - 6 * x.re - 6 * z.re ≤ -τ) :
    ‖residualClosed Q A eta v x w z - 1‖ ≤ 20 * Q ^ (-τ) := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  set V := coordV Q z with hVdef
  set R := coordR Q A x z with hRdef
  set W := coordW Q v w with hWdef
  set D := coordD Q eta v x with hDdef
  set K := coordK Q eta x w with hKdef
  set T := Q ^ (-τ) with hTdef
  have hT : 0 ≤ T := Real.rpow_nonneg hQ0.le _
  have hle (a : ℝ) (ha : a ≤ -τ) : Q ^ a ≤ T :=
    Real.rpow_le_rpow_of_exponent_le hQ1 ha
  have hprod (a b aa bb : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (haa : a ≤ Q ^ aa) (hbb : b ≤ Q ^ bb) : a * b ≤ Q ^ (aa + bb) := by
    calc a * b ≤ Q ^ aa * Q ^ bb := mul_le_mul haa hbb hb (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (aa + bb) := (Real.rpow_add hQ0 _ _).symm
  have hVn : ‖V‖ ≤ Q ^ (-6 * z.re) := by rw [hVdef, coordV_norm Q hQ0]
  have hRn : ‖R‖ ≤ Q ^ (4 - 6 * x.re - 6 * z.re) := coordR_norm_le Q hQ0 A x z hA
  have hWn : ‖W‖ ≤ Q ^ (-w.re) := coordW_norm_le Q hQ0 v w hv
  have hDn : ‖D‖ ≤ Q ^ (-x.re) := coordD_norm_le Q hQ0 eta v x heta hv
  have hKn : ‖K‖ ≤ Q ^ (1 - x.re - w.re) := coordK_norm_le Q hQ1 eta x w heta
  have hqn : ‖(Q : ℂ)⁻¹‖ ≤ Q ^ (-1 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, Real.rpow_neg_one]
  have hV1 : ‖V‖ ≤ 1 := hVn.trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
  have hDh : ‖D‖ ≤ 1 / 2 := hDn.trans (rpow_le_half Q _ hQ (by linarith))
  have t1 : ‖V‖ * ‖W‖ ≤ T :=
    (hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hVn hWn).trans (hle _ (by linarith))
  have t2 : ‖D‖ * ‖V‖ ≤ T :=
    (hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hDn hVn).trans (hle _ (by linarith))
  have t3 : ‖D‖ * ‖W‖ ≤ T :=
    (hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hDn hWn).trans (hle _ (by linarith))
  have t4 : ‖D‖ * ‖V‖ * ‖W‖ ≤ T := by
    calc ‖D‖ * ‖V‖ * ‖W‖ = (‖D‖ * ‖W‖) * ‖V‖ := by ring
      _ ≤ ‖D‖ * ‖W‖ := mul_le_of_le_one_right (by positivity) hV1
      _ ≤ T := t3
  have t5 : ‖K‖ * ‖V‖ ≤ T :=
    (hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hKn hVn).trans (hle _ (by linarith))
  have t6 : ‖K‖ * ‖V‖ * ‖W‖ ≤ T := by
    have h := hprod _ _ _ _ (by positivity) (norm_nonneg _)
      (hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hKn hVn) hWn
    exact h.trans (hle _ (by linarith))
  have hRV := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hRn hVn
  have hRW := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hRn hWn
  have hRWW := hprod _ _ _ _ (by positivity) (norm_nonneg _) hRW hWn
  have t7 : ‖R‖ * ‖V‖ * ‖W‖ ^ 2 ≤ T := by
    have h := hprod _ _ _ _ (by positivity) (norm_nonneg _)
      (hprod _ _ _ _ (by positivity) (norm_nonneg _) hRV hWn) hWn
    calc ‖R‖ * ‖V‖ * ‖W‖ ^ 2 = ‖R‖ * ‖V‖ * ‖W‖ * ‖W‖ := by ring
      _ ≤ T := h.trans (hle _ (by linarith))
  have t8 : ‖R‖ * ‖W‖ ^ 2 ≤ T := by
    calc ‖R‖ * ‖W‖ ^ 2 = ‖R‖ * ‖W‖ * ‖W‖ := by ring
      _ ≤ T := hRWW.trans (hle _ (by linarith))
  have t9 : ‖R‖ * ‖(Q : ℂ)⁻¹‖ ≤ T :=
    (hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hRn hqn).trans (hle _ (by linarith))
  have t10 : ‖R‖ * ‖(Q : ℂ)⁻¹‖ * ‖W‖ ≤ T := by
    have h := hprod _ _ _ _ (by positivity) (norm_nonneg _)
      (hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) hRn hqn) hWn
    exact h.trans (hle _ (by linarith))
  have hnum : ‖-V * W + D * V + D * W - D * V * W - K * V + K * V * W
      + R * (V * W ^ 2 - W ^ 2 + (Q : ℂ)⁻¹ * W - (Q : ℂ)⁻¹)‖ ≤ 10 * T := by
    have e : -V * W + D * V + D * W - D * V * W - K * V + K * V * W
        + R * (V * W ^ 2 - W ^ 2 + (Q : ℂ)⁻¹ * W - (Q : ℂ)⁻¹) =
        -(V * W) + D * V + D * W - D * V * W - K * V + K * V * W
        + R * V * W ^ 2 - R * W ^ 2 + R * (Q : ℂ)⁻¹ * W - R * (Q : ℂ)⁻¹ := by ring
    rw [e]
    have n1 := norm_add_le (-(V * W) + D * V + D * W - D * V * W - K * V + K * V * W
        + R * V * W ^ 2 - R * W ^ 2 + R * (Q : ℂ)⁻¹ * W) (-(R * (Q : ℂ)⁻¹))
    simp only [← sub_eq_add_neg, norm_neg] at n1
    refine n1.trans ?_
    have bound : ∀ a b : ℂ, ‖a - b‖ ≤ ‖a‖ + ‖b‖ := fun a b => norm_sub_le a b
    have bound' : ∀ a b : ℂ, ‖a + b‖ ≤ ‖a‖ + ‖b‖ := fun a b => norm_add_le a b
    simp only [norm_mul] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 ⊢
    have c1 := bound' (-(V * W) + D * V + D * W - D * V * W - K * V + K * V * W
        + R * V * W ^ 2 - R * W ^ 2) (R * (Q : ℂ)⁻¹ * W)
    have c2 := bound (-(V * W) + D * V + D * W - D * V * W - K * V + K * V * W
        + R * V * W ^ 2) (R * W ^ 2)
    have c3 := bound' (-(V * W) + D * V + D * W - D * V * W - K * V + K * V * W) (R * V * W ^ 2)
    have c4 := bound' (-(V * W) + D * V + D * W - D * V * W - K * V) (K * V * W)
    have c5 := bound (-(V * W) + D * V + D * W - D * V * W) (K * V)
    have c6 := bound (-(V * W) + D * V + D * W) (D * V * W)
    have c7 := bound' (-(V * W) + D * V) (D * W)
    have c8 := bound' (-(V * W)) (D * V)
    simp only [norm_mul, norm_pow, norm_neg] at c1 c2 c3 c4 c5 c6 c7 c8
    linarith
  have hden : 1 / 2 ≤ ‖1 - D‖ := by
    have h := norm_sub_norm_le (1 : ℂ) D
    rw [norm_one] at h
    linarith
  have hpos : 0 < ‖1 - D‖ := by linarith
  unfold residualClosed
  simp only [← hVdef, ← hRdef, ← hWdef, ← hDdef, ← hKdef, add_sub_cancel_left]
  rw [norm_div, div_le_iff₀ hpos]
  nlinarith

/-- At OpenAI's principal point (`w = 1`, `z = 1/6`, `v = 1`) on `Re s ≥ ½` the residual's defect is at most `20/Q`. -/
theorem principal_residual_bound {Q : ℝ} {A η s : ℂ} (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1)
    (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖residualClosed Q A η 1 s 1 (1 / 6) - 1‖ ≤ 20 * Q ^ (-1 : ℝ) := by
  have h6 : ((1 / 6 : ℂ)).re = 1 / 6 := by norm_num
  apply residualClosed_bound_of_exponents Q A η 1 s 1 (1 / 6) 1 hQ hA hη (by simp) hs
  all_goals simp only [Complex.one_re, h6]
  all_goals linarith

/-- The principal point's motive coordinate is strictly inside the unit disc on `Re s > ½`. -/
theorem principal_coordR_lt_one {Q : ℝ} {A s : ℂ} (hQ : 1 < Q) (hA : ‖A‖ ≤ 1) (hs : (1 / 2 : ℝ) < s.re) :
    ‖coordR Q A s (1 / 6)‖ < 1 := by
  have h6 : ((1 / 6 : ℂ)).re = 1 / 6 := by norm_num
  refine (coordR_norm_le Q (by linarith) A s (1 / 6) hA).trans_lt ?_
  rw [h6]
  exact Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)

lemma one_sub_ne_zero_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) : 1 - a ≠ 0 := by
  intro h
  have : a = 1 := by linear_combination -h
  rw [this, norm_one] at ha
  exact lt_irrefl _ ha

/-- OpenAI's principal correction is nonzero on `Re s > ½`: it is `residualClosed / (1 − R)`. -/
theorem principal_correction_ne_zero_strict {Q : ℝ} {A η s : ℂ}
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : (1 / 2 : ℝ) < s.re) :
    unramifiedClosed Q A η 1 s 1 (1 / 6) ≠ 0 := by
  have hQ0 : 0 < Q := by linarith
  have hQ4 : 4 ≤ Q := by linarith
  have hV : 1 - coordV Q (1 / 6) ≠ 0 := by
    apply one_sub_ne_zero_of_norm_le_half
    rw [coordV_norm Q hQ0]
    exact rpow_le_half Q _ hQ4 (by norm_num)
  have hD : 1 - coordD Q η 1 s ≠ 0 := by
    apply one_sub_ne_zero_of_norm_le_half
    exact (coordD_norm_le Q hQ0 η 1 s hη (by simp)).trans (rpow_le_half Q _ hQ4 (by linarith))
  have hR : 1 - coordR Q A s (1 / 6) ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (principal_coordR_lt_one (by linarith) hA hs)
  have hres := principal_residual_bound hQ4 hA hη hs.le
  have hsmall : 20 * Q ^ (-1 : ℝ) < 1 := by
    rw [Real.rpow_neg_one]
    rw [← div_eq_mul_inv, div_lt_one hQ0]
    linarith
  have hres0 : residualClosed Q A η 1 s 1 (1 / 6) ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hres
    linarith
  intro h0
  apply hres0
  rw [← unramifiedClosed_mul_one_sub_R Q A η 1 s 1 (1 / 6) hV hR hD, h0, zero_mul]

/-- **OpenAI's principal slot factor is differentiable on `Re s > ½`.** -/
theorem principalSlot_differentiableAt_strict {Q : ℝ} {A η s : ℂ}
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : (1 / 2 : ℝ) < s.re) :
    DifferentiableAt ℂ (principalSlot Q A η) s := by
  have hQ0 : 0 < Q := by linarith
  have hQ4 : 4 ≤ Q := by linarith
  have hQnz : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ0.ne'
  have hV : 1 - coordV Q (1 / 6) ≠ 0 := by
    apply one_sub_ne_zero_of_norm_le_half
    rw [coordV_norm Q hQ0]
    exact rpow_le_half Q _ hQ4 (by norm_num)
  have hD : 1 - coordD Q η 1 s ≠ 0 := by
    apply one_sub_ne_zero_of_norm_le_half
    exact (coordD_norm_le Q hQ0 η 1 s hη (by simp)).trans (rpow_le_half Q _ hQ4 (by linarith))
  have hR : 1 - coordR Q A s (1 / 6) ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (principal_coordR_lt_one (by linarith) hA hs)
  have hr := coordR_differentiable Q hQ0 A (1 / 6)
  have hd := coordD_differentiable Q hQ0 η 1
  have hk := coordK_differentiable Q hQ0 η 1
  have hp : DifferentiableAt ℂ (principalMarked Q A η) s := by
    unfold principalMarked markedFactor
    fun_prop (disch := first | assumption | exact Or.inl hQnz)
  have hb : Differentiable ℂ (fun s : ℂ => star η * (Q : ℂ) ^ s) :=
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hQ0.ne'))).const_mul _
  have hrep : DifferentiableAt ℂ (principalReplacement Q A η) s := by
    unfold principalReplacement compensatedReplacement
    fun_prop (disch := first | assumption | exact Or.inl hQnz)
  exact hrep.div (unramifiedClosed_differentiableAt Q hQ0 A η 1 s 1 (1 / 6) hR hV hD)
    (principal_correction_ne_zero_strict hQ hA hη hs)

/-! ## On the band `Re x ≥ 51/100`

The ½ chain's lines are `Re x = β + e`. With `51/100 ≤ β` (OpenAI's own band, `terminal_band_half`) the motive
coordinate is strictly inside the unit disc on OpenAI's regions and the residual is summable over primes. -/

/-- On `Re x ≥ 51/100`, `Re z ≥ 4/25`: `‖R‖ ≤ Q^{−1/50} < 1`. -/
theorem coordR_band_lt_one {Q : ℝ} {A x z : ℂ} (hQ : 1 < Q) (hA : ‖A‖ ≤ 1) (hx : (51 / 100 : ℝ) ≤ x.re)
    (hz : (4 / 25 : ℝ) ≤ z.re) : ‖coordR Q A x z‖ < 1 :=
  (coordR_norm_le Q (by linarith) A x z hA).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith))

/-- **OpenAI's Euler denominators on the band**: `1 − R, 1 − V, 1 − D ≠ 0` on `Re x ≥ 51/100`, `Re z ≥ 4/25`
(at `Re x = ½` this fails: `HalfEulerWalls.open_region_denominators_half_false`). -/
theorem open_region_denominators_band (Q : ℝ) (A eta v x z : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (he : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (51 / 100 : ℝ) ≤ x.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    1 - coordR Q A x z ≠ 0 ∧ 1 - coordV Q z ≠ 0 ∧ 1 - coordD Q eta v x ≠ 0 := by
  have hQ0 : 0 < Q := by linarith
  refine ⟨one_sub_ne_zero_of_norm_lt_one (coordR_band_lt_one (by linarith) hA hx hz), ?_, ?_⟩
  · apply one_sub_ne_zero_of_norm_le_half
    rw [coordV_norm Q hQ0]
    exact rpow_le_half Q _ hQ (by linarith)
  · apply one_sub_ne_zero_of_norm_le_half
    exact (coordD_norm_le Q hQ0 eta v x he hv).trans (rpow_le_half Q _ hQ (by linarith))

/-- **The residual on OpenAI's open region at the band**: defect `≤ 20 Q^{−51/50}` on `Re x ≥ 51/100`,
`Re w ≥ 9/10`, `Re z ≥ 4/25` (exponent above 1: summable over primes). -/
theorem residualClosed_band_bound (Q : ℝ) (A eta v x w z : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (51 / 100 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖residualClosed Q A eta v x w z - 1‖ ≤ 20 * Q ^ (-(51 / 50 : ℝ)) :=
  residualClosed_bound_of_exponents Q A eta v x w z (51 / 50) hQ hA heta hv (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- **OpenAI's marked factor on the band**: `‖regionMarked‖ ≤ 16` on `Re x ≥ 51/100`, `Re w ≥ 19/20`,
`Re z ≥ 33/200` once `Q ≥ 2^20` (then `‖R‖ ≤ Q^{−1/20} ≤ ½`; at `Re x = ½` it fails:
`HalfEulerWalls.marked_bound_half_false`). -/
theorem marked_bound_band (Q : ℝ) (A η x w z : ℂ) (hQ : (2 : ℝ) ^ 20 ≤ Q)
    (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hx : (51 / 100 : ℝ) ≤ x.re)
    (hw : (19 / 20 : ℝ) ≤ w.re) (hz : (33 / 200 : ℝ) ≤ z.re) :
    ‖PrincipalSlotEstimate.regionMarked Q A η x w z‖ ≤ 16 := by
  have h4 : (4 : ℝ) ≤ Q := le_trans (by norm_num) hQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hR : ‖coordR Q A x z‖ ≤ 1 / 2 := by
    refine (coordR_norm_le Q hQ0 A x z hA).trans ?_
    have h1 : Q ^ (4 - 6 * x.re - 6 * z.re) ≤ Q ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have h2 : Q ^ (-(1 / 20 : ℝ)) ≤ ((2 : ℝ) ^ 20) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hQ (by norm_num)
    have h3 : ((2 : ℝ) ^ 20) ^ (-(1 / 20 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    linarith
  have hV : ‖coordV Q z‖ ≤ 1 / 2 := by
    rw [coordV_norm Q hQ0]; exact rpow_le_half Q _ h4 (by linarith)
  have hq : ‖(Q : ℂ)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hK : ‖coordK Q η x w‖ ≤ 1 :=
    (coordK_norm_le Q hQ1 η x w hη).trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
  have hD : ‖coordD Q η 1 x‖ ≤ 1 :=
    (coordD_norm_le Q hQ0 η 1 x hη (by simp)).trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
  have hW : ‖coordW Q 1 w‖ ≤ 1 :=
    (coordW_norm_le Q hQ0 1 w (by simp)).trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
  set R := coordR Q A x z
  set V := coordV Q z
  set q := (Q : ℂ)⁻¹
  set K := coordK Q η x w
  set D := coordD Q η 1 x
  set W := coordW Q 1 w
  have h1R : 1 / 2 ≤ ‖1 - R‖ := by
    have := norm_sub_norm_le (1 : ℂ) R; rw [norm_one] at this; linarith
  have h1V : 1 / 2 ≤ ‖1 - V‖ := by
    have := norm_sub_norm_le (1 : ℂ) V; rw [norm_one] at this; linarith
  have h1q : ‖1 - q‖ ≤ 3 / 2 := by
    have := norm_sub_le (1 : ℂ) q; rw [norm_one] at this; linarith
  have hnum1 : ‖R * (1 - q) - K * V ^ 1‖ ≤ 5 / 4 := by
    rw [pow_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg R, norm_nonneg (1 - q), norm_nonneg K, norm_nonneg V]
  have hfrac : ‖(R * (1 - q) - K * V ^ 1) / (1 - V)‖ ≤ 5 / 2 := by
    rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith
  have hJ : ‖-D + W * R‖ ≤ 3 / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul]
    nlinarith [norm_nonneg W, norm_nonneg R]
  unfold PrincipalSlotEstimate.regionMarked markedFactor
  rw [norm_div, div_le_iff₀ (by linarith)]
  have := norm_add_le ((R * (1 - q) - K * V ^ 1) / (1 - V)) (-D + W * R)
  nlinarith

end Bridge.HalfEuler

end

end OAI
