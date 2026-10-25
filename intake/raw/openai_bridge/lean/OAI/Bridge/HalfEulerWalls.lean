import OAI.Bridge.HalfEuler
import OAI.Bridge.HalfChain.Detector.EulerRegion
import OAI.Bridge.HalfChain.Detector.GlobalRegion
import OAI.Bridge.HalfChain.Detector.GlobalHolomorphic
import OAI.Bridge.HalfChain.Detector.FiniteProductBounds
import OAI.Bridge.HalfChain.PrincipalSlotEstimate

/-!
# The ½ chain's remaining Euler leaves are false as stated (2026-10-24)

Six of the ½ chain's Euler leaves (`scripts/half_patches.py` `SORRY`) are OpenAI's statements with θ = 41999/48000
replaced by ½. Each is refuted here at one explicit point, and the `example`s check that the refuted statement is
exactly the leaf's. The points sit at `Re x = ½`, `z = 1/6`, `w = 1`, where the motive coordinate is
`R = A·Q^{4 − 6x − 6z} = A`.

* `unramifiedClosed_second_region_bound_half_false`, `unramifiedClosed_open_region_bound_half_false`: at `A = −1`
  (`R = −1`) OpenAI's local factor is `residualClosed/(1 − R) ≈ ½`, so `‖U − 1‖ ≈ ½`, not `≤ 240 Q^{−1.7}`.
* `open_region_denominators_half_false`: at `A = 1`, `R = 1`.
* `marked_bound_half_false`: at `A = 19/20`, `Q = 4` the marked factor `R(1 + q)/(1 − R)` is `95/4 > 16`.
* `principal_marked_error_bounds_half_false`, `region_marked_error_bounds_half_false`: at `A = −1`, `η = 1`,
  `Q = 484`, `‖B‖·‖P + D‖ ≥ 22 · 0.248`, against `28/22`. This is not the Euler factor: OpenAI's slot replacement
  `B = η̄ Q^s` multiplies the marked factor `P ≈ R/(1 − R)`, and `principalSlot + 1 = B·R·(1 − q)·(1 + O(Q^{−1/2}))
  + O(Q^{−1/2})` (exact form: `principalSlot_add_one_eq`), of size `Q^{3 − 5 Re s}`. It decays only for
  `Re s > 3/5` (region slot, `Re z ≥ 33/200`: `Re s > 301/500`).
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Bridge.HalfEulerWalls
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbeLocal SevenEighths.PrincipalSlotEstimate

lemma coordR_half_sixth (Q : ℝ) (A : ℂ) : coordR Q A (1 / 2) (1 / 6) = A := by
  unfold coordR
  rw [show (4 : ℂ) - 6 * (1 / 2) - 6 * (1 / 6) = 0 by norm_num, Complex.cpow_zero, mul_one]

lemma coordD_zero (Q : ℝ) (v x : ℂ) : coordD Q 0 v x = 0 := by simp [coordD]

lemma coordK_zero (Q : ℝ) (x w : ℂ) : coordK Q 0 x w = 0 := by simp [coordK]

lemma re_half : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num

lemma re_sixth : ((1 / 6 : ℂ)).re = 1 / 6 := by norm_num

/-- OpenAI's local factor at `R = −1` (`A = −1`, `x = ½`, `z = 1/6`, `w = 1`, `η = 0`). -/
lemma unramifiedClosed_at_minus_one (Q : ℝ) (hQ : 1 < Q) :
    unramifiedClosed Q (-1) 0 1 (1 / 2) 1 (1 / 6) - 1 =
      ((-(Q⁻¹ ^ 2) - (1 - Q⁻¹) ^ 2 * (1 + Q⁻¹) / 2 : ℝ) : ℂ) := by
  have hq : (1 : ℂ) - (Q : ℂ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h' : (Q : ℂ) = 1 := by
      have := congrArg (·⁻¹) h
      simpa using this.symm
    have := congrArg Complex.re h'
    simp at this
    linarith
  unfold unramifiedClosed continuedCorrection markedFactor
  simp only [coordR_half_sixth, principal_V, principal_W, coordD_zero, coordK_zero]
  push_cast
  generalize (Q : ℂ)⁻¹ = q at hq ⊢
  field_simp
  ring

lemma norm_unramifiedClosed_at_minus_one (Q : ℝ) (hQ : 4 ≤ Q) :
    1 / 4 ≤ ‖unramifiedClosed Q (-1) 0 1 (1 / 2) 1 (1 / 6) - 1‖ := by
  have hQ0 : 0 < Q := by linarith
  rw [unramifiedClosed_at_minus_one Q (by linarith), Complex.norm_real, Real.norm_eq_abs]
  have hqi : Q⁻¹ ≤ 1 / 4 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hQ
  have hqi0 : 0 < Q⁻¹ := inv_pos.mpr hQ0
  have h1 : (3 / 4 : ℝ) ≤ 1 - Q⁻¹ := by linarith
  have h2 : (9 / 16 : ℝ) ≤ (1 - Q⁻¹) ^ 2 := by nlinarith
  rw [abs_of_neg (by nlinarith)]
  nlinarith

lemma rpow_le_inv (Q a : ℝ) (hQ : 1 ≤ Q) (ha : a ≤ -1) : Q ^ a ≤ Q⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hQ ha

/-- **OpenAI's second-region Euler bound at ½ is false**: at `Q = 10⁴`, `A = −1`, `x = ½`, `w = 1`, `z = 1/6`,
`‖U − 1‖ ≥ 1/4 > 240 Q^{−18149/10000}`. -/
theorem unramifiedClosed_second_region_bound_half_false :
    ¬ ∀ (Q : ℝ) (A eta v x w z : ℂ), 4 ≤ Q → ‖A‖ ≤ 1 → ‖eta‖ ≤ 1 → ‖v‖ ≤ 1 →
      (1 / 2 : ℝ) ≤ x.re → (19 / 20 : ℝ) ≤ w.re → (33 / 200 : ℝ) ≤ z.re →
      ‖unramifiedClosed Q A eta v x w z - 1‖ ≤ 240 * Q ^ (-(18149 / 10000 : ℝ)) := by
  intro h
  have hb := h 10000 (-1) 0 1 (1 / 2) 1 (1 / 6) (by norm_num) (by simp) (by simp) (by simp)
    (by rw [re_half]) (by simp; norm_num) (by rw [re_sixth]; norm_num)
  have hl := norm_unramifiedClosed_at_minus_one 10000 (by norm_num)
  have hr := rpow_le_inv 10000 (-(18149 / 10000 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hr
  linarith

/-- **OpenAI's open-region Euler bound at ½ is false** (same point). -/
theorem unramifiedClosed_open_region_bound_half_false :
    ¬ ∀ (Q : ℝ) (A eta v x w z : ℂ), 4 ≤ Q → ‖A‖ ≤ 1 → ‖eta‖ ≤ 1 → ‖v‖ ≤ 1 →
      (1 / 2 : ℝ) ≤ x.re → (9 / 10 : ℝ) ≤ w.re → (4 / 25 : ℝ) ≤ z.re →
      ‖unramifiedClosed Q A eta v x w z - 1‖ ≤ 240 * Q ^ (-(17 / 10 : ℝ)) := by
  intro h
  have hb := h 10000 (-1) 0 1 (1 / 2) 1 (1 / 6) (by norm_num) (by simp) (by simp) (by simp)
    (by rw [re_half]) (by simp; norm_num) (by rw [re_sixth]; norm_num)
  have hl := norm_unramifiedClosed_at_minus_one 10000 (by norm_num)
  have hr := rpow_le_inv 10000 (-(17 / 10 : ℝ)) (by norm_num) (by norm_num)
  norm_num at hr
  linarith

/-- **OpenAI's Euler denominators at ½ are not all nonzero**: at `A = 1`, `x = ½`, `z = 1/6`, `R = 1`. -/
theorem open_region_denominators_half_false :
    ¬ ∀ (Q : ℝ) (A eta v x z : ℂ), 4 ≤ Q → ‖A‖ ≤ 1 → ‖eta‖ ≤ 1 → ‖v‖ ≤ 1 →
      1 / 2 ≤ x.re → 4 / 25 ≤ z.re →
      1 - coordR Q A x z ≠ 0 ∧ 1 - coordV Q z ≠ 0 ∧ 1 - coordD Q eta v x ≠ 0 := by
  intro h
  have hd := (h 4 1 0 1 (1 / 2) (1 / 6) le_rfl (by simp) (by simp) (by simp)
    (by rw [re_half]) (by rw [re_sixth]; norm_num)).1
  apply hd
  rw [coordR_half_sixth]
  ring

/-- **OpenAI's marked-factor bound at ½ is false**: at `Q = 4`, `A = 19/20`, `η = 0`, `x = ½`, `w = 1`, `z = 1/6` the
marked factor is `R(1 + q)/(1 − R) = 95/4`. -/
theorem marked_bound_half_false :
    ¬ ∀ (Q : ℝ) (A η x w z : ℂ), 4 ≤ Q → ‖A‖ ≤ 1 → ‖η‖ ≤ 1 → 1 / 2 ≤ x.re →
      19 / 20 ≤ w.re → 33 / 200 ≤ z.re → ‖PrincipalSlotEstimate.regionMarked Q A η x w z‖ ≤ 16 := by
  intro h
  have hb := h 4 (19 / 20) 0 (1 / 2) 1 (1 / 6) le_rfl
    (by rw [show (19 / 20 : ℂ) = ((19 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; norm_num)
    (by simp) (by rw [re_half]) (by simp; norm_num) (by rw [re_sixth]; norm_num)
  have he : PrincipalSlotEstimate.regionMarked 4 (19 / 20) 0 (1 / 2) 1 (1 / 6) = ((95 / 4 : ℝ) : ℂ) := by
    unfold PrincipalSlotEstimate.regionMarked markedFactor
    simp only [coordR_half_sixth, principal_V, principal_W, coordD_zero, coordK_zero]
    push_cast
    norm_num
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hb
  norm_num at hb

/-- OpenAI's principal marked factor plus `D` at `R = −1` (`A = −1`, `x = ½`), in closed form. -/
lemma principalMarked_add_D_at_minus_one (Q : ℝ) (hQ : 1 < Q) (η : ℂ) :
    principalMarked Q (-1) η (1 / 2) + coordD Q η 1 (1 / 2) =
      (-1 - coordK Q η (1 / 2) 1 * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹) + coordD Q η 1 (1 / 2) - (Q : ℂ)⁻¹) / 2 := by
  have hq : (1 : ℂ) - (Q : ℂ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h' : (Q : ℂ) = 1 := by
      have := congrArg (·⁻¹) h
      simpa using this.symm
    have := congrArg Complex.re h'
    simp at this
    linarith
  unfold principalMarked markedFactor
  simp only [coordR_half_sixth, principal_V, principal_W]
  generalize (Q : ℂ)⁻¹ = q at hq ⊢
  field_simp
  ring

/-- **OpenAI's principal slot error at ½ is false**: at `Q = 484`, `A = −1`, `η = 1`, `s = ½`,
`‖B‖·‖P + D‖ ≥ 22 · 0.248 > 28/22`. -/
theorem principal_marked_error_bounds_half_false :
    ¬ ∀ {Q : ℝ} {A η s : ℂ}, 480 ≤ Q → ‖A‖ ≤ 1 → ‖η‖ = 1 → 1 / 2 ≤ s.re →
      ‖principalMarked Q A η s + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(1 / 2 : ℝ)) ∧
      ‖star η * (Q : ℂ) ^ s‖ * ‖principalMarked Q A η s + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(1 / 2 : ℝ)) := by
  intro h
  set Q : ℝ := 484 with hQdef
  have hQ0 : 0 < Q := by norm_num [hQdef]
  have hQ1 : 1 ≤ Q := by norm_num [hQdef]
  have hb := (h (Q := Q) (A := -1) (η := 1) (s := 1 / 2) (by norm_num [hQdef]) (by simp) (by simp)
    (by rw [re_half])).2
  rw [principal_B_norm hQ0 1 (1 / 2) (by simp), re_half,
    principalMarked_add_D_at_minus_one Q (by norm_num [hQdef]) 1] at hb
  -- the closed form's size
  set K := coordK Q 1 (1 / 2) 1
  set D := coordD Q 1 1 (1 / 2)
  have hK : ‖K‖ ≤ 1 / 2 := by
    refine (coordK_norm_le Q hQ1 1 (1 / 2) 1 (by simp)).trans ?_
    rw [re_half, Complex.one_re]
    exact rpow_le_half Q _ (by norm_num [hQdef]) (by norm_num)
  have hD : ‖D‖ ≤ 1 / 2 := by
    refine (coordD_norm_le Q hQ0 1 1 (1 / 2) (by simp) (by simp)).trans ?_
    rw [re_half]
    exact rpow_le_half Q _ (by norm_num [hQdef]) (by norm_num)
  have hqn : ‖(Q : ℂ)⁻¹‖ = 1 / 484 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, hQdef]; norm_num
  have h1q : 483 / 484 ≤ ‖1 - (Q : ℂ)⁻¹‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Q : ℂ)⁻¹
    rw [norm_one, hqn] at this
    linarith
  have hKq : ‖K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹)‖ ≤ 1 / 966 := by
    rw [norm_div, norm_mul, hqn, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg K]
  have hPD : (62 / 250 : ℝ) ≤ ‖(-1 - K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹) + D - (Q : ℂ)⁻¹) / 2‖ := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, le_div_iff₀ (by norm_num)]
    have e : (-1 - K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹) + D - (Q : ℂ)⁻¹) =
        -(1 + K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹) - D + (Q : ℂ)⁻¹) := by ring
    rw [e, norm_neg]
    have t1 := norm_sub_norm_le (1 : ℂ) (-(K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹)) + D - (Q : ℂ)⁻¹)
    have t2 := norm_sub_le (-(K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹)) + D) (Q : ℂ)⁻¹
    have t3 := norm_add_le (-(K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹))) D
    rw [norm_neg] at t3
    rw [norm_one] at t1
    have e2 : (1 : ℂ) - (-(K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹)) + D - (Q : ℂ)⁻¹) =
        1 + K * (Q : ℂ)⁻¹ / (1 - (Q : ℂ)⁻¹) - D + (Q : ℂ)⁻¹ := by ring
    rw [e2] at t1
    linarith
  -- `Q^{1/2} = 22`
  have hs : Q ^ (1 / 2 : ℝ) = 22 := by
    rw [← Real.sqrt_eq_rpow, hQdef, show (484 : ℝ) = 22 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsi : Q ^ (-(1 / 2 : ℝ)) = 1 / 22 := by
    rw [Real.rpow_neg hQ0.le, hs]; norm_num
  rw [hs, hsi] at hb
  nlinarith

/-- **OpenAI's region slot error at ½ is false**: at `w = 1`, `z = 1/6` OpenAI's region marked factor is its principal
one, so the same point refutes it. -/
theorem region_marked_error_bounds_half_false :
    ¬ ∀ {Q : ℝ} {A η s w z : ℂ}, 480 ≤ Q → ‖A‖ ≤ 1 → ‖η‖ = 1 → 1 / 2 ≤ s.re → 19 / 20 ≤ w.re → 33 / 200 ≤ z.re →
      ‖regionMarked Q A η s w z + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(1 / 2 : ℝ)) ∧
      ‖star η * (Q : ℂ) ^ s‖ * ‖regionMarked Q A η s w z + coordD Q η 1 s‖ ≤ 28 * Q ^ (-(1 / 2 : ℝ)) := by
  intro h
  apply principal_marked_error_bounds_half_false
  intro Q A η s hQ hA hη hs
  exact h hQ hA hη hs (w := 1) (z := 1 / 6) (by simp; norm_num) (by rw [re_sixth]; norm_num)

/-! The refuted statements are exactly the ½ chain's leaves. -/

example : False := unramifiedClosed_second_region_bound_half_false
  (fun Q A eta v x w z hQ hA he hv hx hw hz =>
    ProbeEuler.unramifiedClosed_second_region_bound_half Q A eta v x w z hQ hA he hv hx hw hz)
example : False := unramifiedClosed_open_region_bound_half_false
  (fun Q A eta v x w z hQ hA he hv hx hw hz =>
    ProbeEuler.unramifiedClosed_open_region_bound_half Q A eta v x w z hQ hA he hv hx hw hz)
example : False := open_region_denominators_half_false
  (fun Q A eta v x z hQ hA he hv hx hz => ProbeEuler.open_region_denominators_half Q A eta v x z hQ hA he hv hx hz)
example : False := marked_bound_half_false
  (fun Q A η x w z hQ hA he hx hw hz => ProbeFiniteProductBounds.marked_bound_half Q A η x w z hQ hA he hx hw hz)
example : False := principal_marked_error_bounds_half_false
  (fun hQ hA hη hs => PrincipalSlotEstimate.principal_marked_error_bounds_half hQ hA hη hs)
example : False := region_marked_error_bounds_half_false
  (fun hQ hA hη hs hw hz => PrincipalSlotEstimate.region_marked_error_bounds_half hQ hA hη hs hw hz)

end Bridge.HalfEulerWalls

end

end OAI

namespace OAI

noncomputable section

namespace Bridge.HalfEulerWalls
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbeLocal SevenEighths.PrincipalSlotEstimate

/-- The algebra behind `principalSlot_add_one_eq` (OpenAI's principal slot at `V = W = q`, `B·D = 1`). -/
lemma slot_algebra (q D R K B : ℂ) (hq : 1 - q ≠ 0) (hD : 1 - D ≠ 0) (hR : 1 - R ≠ 0) (hBD : B * D = 1)
    (hU : (1 - q * q + (1 - q) * (1 - q) * (((R * (1 - q) - K * q) / (1 - q) + (-D + q * R)) / (1 - R))) /
      (1 - D) ≠ 0) :
    (((B - q) * (1 - q) * (1 - q) * (((R * (1 - q) - K * q) / (1 - q) + (-D + q * R)) / (1 - R)) -
        q * (1 - q * q)) / (1 - D) /
      ((1 - q * q + (1 - q) * (1 - q) * (((R * (1 - q) - K * q) / (1 - q) + (-D + q * R)) / (1 - R))) /
        (1 - D)) + 1) *
      ((1 + q) - D * (1 - q) - K * q - R * q * (1 + q)) =
    B * (R * (1 - q ^ 2) - K * q) + (1 - q) * (q - R * q * (1 + q) - K * q - D * (1 - q)) := by
  have hD0 : D ≠ 0 := right_ne_zero_of_mul_eq_one hBD
  have hB : B = D⁻¹ := eq_inv_of_mul_eq_one_left hBD
  subst hB
  set den := (1 + q) - D * (1 - q) - K * q - R * q * (1 + q) with hden
  have hP : ((R * (1 - q) - K * q) / (1 - q) + (-D + q * R)) / (1 - R) =
      (R * (1 - q ^ 2) - K * q - D * (1 - q)) / ((1 - q) * (1 - R)) := by
    field_simp; ring
  have hUe : (1 - q * q + (1 - q) * (1 - q) * (((R * (1 - q) - K * q) / (1 - q) + (-D + q * R)) / (1 - R))) /
      (1 - D) = (1 - q) * den / ((1 - R) * (1 - D)) := by
    rw [hP, hden]; field_simp; ring
  rw [hUe] at hU ⊢
  have hden0 : den ≠ 0 := by intro h; apply hU; rw [h]; simp
  rw [hP]
  field_simp
  ring

/-- **Why the principal slot error fails below `3/5`: OpenAI's principal slot factor in closed form.** With
`q = 1/Q`, `B = η̄ Q^s`, `D = η Q^{−s}` (`B·D = 1`), `K = coordK`, `R = A Q^{3 − 6s}`, on `Re s > ½`:
`(slot + 1)·((1 + q) − D(1 − q) − Kq − Rq(1 + q)) = B·(R(1 − q²) − Kq) + (1 − q)(q − Rq(1 + q) − Kq − D(1 − q))`.
The bracket on the left is `1 + O(Q^{−1/2})`; on the right `‖B·R‖ = Q^{3 − 5 Re s}`, so `slot + 1` is small only for
`Re s > 3/5`. The motive's Euler factor `1 − R` has cancelled. -/
theorem principalSlot_add_one_eq {Q : ℝ} {A η s : ℂ}
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ = 1) (hs : (1 / 2 : ℝ) < s.re) :
    (principalSlot Q A η s + 1) *
        ((1 + (Q : ℂ)⁻¹) - coordD Q η 1 s * (1 - (Q : ℂ)⁻¹) - coordK Q η s 1 * (Q : ℂ)⁻¹ -
          coordR Q A s (1 / 6) * (Q : ℂ)⁻¹ * (1 + (Q : ℂ)⁻¹)) =
      (star η * (Q : ℂ) ^ s) * (coordR Q A s (1 / 6) * (1 - (Q : ℂ)⁻¹ ^ 2) - coordK Q η s 1 * (Q : ℂ)⁻¹) +
        (1 - (Q : ℂ)⁻¹) * ((Q : ℂ)⁻¹ - coordR Q A s (1 / 6) * (Q : ℂ)⁻¹ * (1 + (Q : ℂ)⁻¹) -
          coordK Q η s 1 * (Q : ℂ)⁻¹ - coordD Q η 1 s * (1 - (Q : ℂ)⁻¹)) := by
  have hQ0 : 0 < Q := by linarith
  have hQ4 : 4 ≤ Q := by linarith
  have hV : 1 - coordV Q (1 / 6) ≠ 0 := by
    apply one_sub_ne_zero_of_norm_le_half
    rw [coordV_norm Q hQ0]
    exact rpow_le_half Q _ hQ4 (by norm_num)
  have hD : 1 - coordD Q η 1 s ≠ 0 := by
    apply one_sub_ne_zero_of_norm_le_half
    exact (coordD_norm_le Q hQ0 η 1 s hη.le (by simp)).trans (rpow_le_half Q _ hQ4 (by linarith))
  have hR : 1 - coordR Q A s (1 / 6) ≠ 0 :=
    HalfEuler.one_sub_ne_zero_of_norm_lt_one (HalfEuler.principal_coordR_lt_one (by linarith) hA hs)
  have hU := HalfEuler.principal_correction_ne_zero_strict hQ hA hη.le hs
  have hBD := principal_coord_cancellation hQ0 η s hη
  have hq1 : ((Q : ℂ) ^ (-1 : ℂ)) = (Q : ℂ)⁻¹ := Complex.cpow_neg_one _
  rw [principal_V] at hV
  unfold unramifiedClosed continuedCorrection markedFactor at hU
  simp only [principal_V, principal_W, pow_one] at hU
  unfold principalSlot principalReplacement compensatedReplacement unramifiedClosed continuedCorrection
    principalMarked markedFactor
  simp only [principal_V, principal_W, hq1, pow_one]
  exact slot_algebra _ _ _ _ _ hV hD hR hBD hU
end Bridge.HalfEulerWalls

end

end OAI
