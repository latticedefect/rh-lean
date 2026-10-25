import OAI.Bridge.LowContour

/-!
# The descent's step B: OpenAI's global Euler correction with the motive factored out (2026-10-24)

OpenAI's global correction `globalClosedCorrection η S x w z = ∏'_{𝔭 ∉ S} idealClosedCorrection η 𝔭 x w z` is controlled
on the open region `Re x ≥ θ`, `Re w ≥ 9/10`, `Re z ≥ 4/25` by the per-prime defect `240 Q^{−17/10}`
(`unramifiedClosed_open_region_bound`), which needs `θ = 41999/48000`. At the descent's step B (`θ_B = 30001/48000`) the
defect is `Q^{4 − 6θ_B − 24/25} = Q^{−0.71}`, from the coordinate `R = A Q^{4 − 6x − 6z}` alone: the motive's Euler
factor. `LowContour.unramifiedClosed_mul_one_sub_R` divides it out, `unramifiedClosed · (1 − R) = residualClosed`.

* `residualClosed_global_bound` (**proved**): on OpenAI's open region with `Re x ≥ 5/8`, the residual's defect is at most
  `20 Q^{−37/25}`. Each of its ten monomials is at most `Q^{−37/25}` (the largest is `K·V`, `Q^{1 − x − w − 6z}`), and
  `‖1 − D‖ ≥ ½`. The exponent is above 1, so the residual product over primes converges absolutely.
* `unramifiedClosed_eq_residual_div` (**proved**): on the same region `unramifiedClosed = residualClosed / (1 − R)`, with
  `‖R‖ ≤ Q^{−71/100} < 1`. The factor `∏ (1 − R)⁻¹` is the motive's `L_S(λ̄η⁶, 6(x + z − 1/6) − 3)`, entire by
  `MotiveHecke.motiveContinuation`.
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Bridge.DescentBGlobal
open SevenEighths SevenEighths.ProbeEuler Bridge.LowContour

/-- **The residual's defect on OpenAI's open region at `Re x ≥ 5/8`**: `≤ 20 Q^{−37/25}`. -/
theorem residualClosed_global_bound (Q : ℝ) (A eta v x w z : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hw : (9 / 10 : ℝ) ≤ w.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖residualClosed Q A eta v x w z - 1‖ ≤ 20 * Q ^ (-(37 / 25 : ℝ)) := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  set V := coordV Q z with hVdef
  set R := coordR Q A x z with hRdef
  set W := coordW Q v w with hWdef
  set D := coordD Q eta v x with hDdef
  set K := coordK Q eta x w with hKdef
  set T := Q ^ (-(37 / 25 : ℝ)) with hTdef
  have hT : 0 ≤ T := Real.rpow_nonneg hQ0.le _
  have hle (a : ℝ) (ha : a ≤ -(37 / 25 : ℝ)) : Q ^ a ≤ T :=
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

/-- On OpenAI's open region at `Re x ≥ 5/8` the motive coordinate is small: `‖R‖ ≤ Q^{−71/100}`. -/
theorem coordR_global_bound (Q : ℝ) (hQ : 4 ≤ Q) (A x z : ℂ) (hA : ‖A‖ ≤ 1)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    ‖coordR Q A x z‖ ≤ Q ^ (-(71 / 100 : ℝ)) :=
  (coordR_norm_le Q (by linarith) A x z hA).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

/-- **OpenAI's local factor is the residual over the motive's Euler factor**, on its open region at `Re x ≥ 5/8`. -/
theorem unramifiedClosed_eq_residual_div (Q : ℝ) (A eta v x w z : ℂ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (5 / 8 : ℝ) ≤ x.re) (hz : (4 / 25 : ℝ) ≤ z.re) :
    unramifiedClosed Q A eta v x w z = residualClosed Q A eta v x w z / (1 - coordR Q A x z) := by
  have hQ0 : 0 < Q := by linarith
  have hV : 1 - coordV Q z ≠ 0 := by
    apply ProbeLocal.one_sub_ne_zero_of_norm_le_half
    rw [coordV_norm Q hQ0]
    exact rpow_le_half Q _ hQ (by linarith)
  have hR : 1 - coordR Q A x z ≠ 0 := by
    apply ProbeLocal.one_sub_ne_zero_of_norm_le_half
    exact (coordR_global_bound Q hQ A x z hA hx hz).trans (rpow_le_half Q _ hQ (by norm_num))
  have hD : 1 - coordD Q eta v x ≠ 0 := one_sub_coordD_ne Q hQ eta v x heta hv (by linarith)
  rw [eq_div_iff hR, unramifiedClosed_mul_one_sub_R Q A eta v x w z hV hR hD]

end Bridge.DescentBGlobal

end

end OAI

#print axioms OAI.Bridge.DescentBGlobal.residualClosed_global_bound
#print axioms OAI.Bridge.DescentBGlobal.unramifiedClosed_eq_residual_div
