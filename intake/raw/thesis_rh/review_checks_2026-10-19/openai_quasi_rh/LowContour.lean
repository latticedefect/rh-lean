import OAI.NumberTheory.DirichletL.PrimeRows.FirstBoundary

/-!
# OpenAI's 27/80 contour is the motive factor `(1 − R)⁻¹` (2026-10-20)

OpenAI's first-neighbourhood bound `unramifiedClosed_first_neighborhood_bound` has hypothesis
`hz : 27/80 ≤ z.re`, and `continuedCorrection_first_boundary_*` rounds it to `17/50`. In that proof
`27/80` is used only in `hR : ‖R‖ ≤ Q^(−211/200)` and in the matching `hV`. With
`x.re ≥ 101/200`, `hR` holds exactly when `z.re ≥ 27/80` (`coordR_bound_sharp` shows it fails
below that).

* `unramifiedClosed_mul_one_sub_R`: the local factor times `(1 − R)` is `residualClosed`, given
  in closed form.
* `residualClosed_low_bound`: `residualClosed` satisfies OpenAI's own per-prime bound
  `240·Q^(−1−min ε (1/50))` (`firstPrimeDefectBound`) for every `z.re ≥ 7/40`. The bound uses the
  coupling `x.re + w.re ≥ 1 + ε` for the `R·W²` term.

So below `27/80` the only obstruction in OpenAI's first-neighbourhood product is the Euler factor
`(1 − R)⁻¹`, `R = A·Q^(4−6x−6z)` with `A = actualAPhase`. By `Bridge.MotiveEuler.actualAPhase_unit`
that is a Hecke character of infinity type 6, so `∏(1 − R)⁻¹ = L(λ̄η⁶, 6x + 6z − 4)`.
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Bridge.LowContour
open SevenEighths SevenEighths.ProbeEuler
local notation "O" => HeckeFamily.O

/-- The local factor with the motive's Euler factor removed, in closed form. -/
def residualClosed (Q : ℝ) (A eta v x w z : ℂ) : ℂ :=
  let V := coordV Q z
  let R := coordR Q A x z
  let W := coordW Q v w
  let D := coordD Q eta v x
  let K := coordK Q eta x w
  let q := (Q : ℂ)⁻¹
  1 + (-V * W + D * V + D * W - D * V * W - K * V + K * V * W
      + R * (V * W ^ 2 - W ^ 2 + q * W - q)) / (1 - D)

/-- **OpenAI's local factor times `(1 − R)` is the residual.** -/
theorem unramifiedClosed_mul_one_sub_R (Q : ℝ) (A eta v x w z : ℂ)
    (hV : 1 - coordV Q z ≠ 0) (hR : 1 - coordR Q A x z ≠ 0) (hD : 1 - coordD Q eta v x ≠ 0) :
    unramifiedClosed Q A eta v x w z * (1 - coordR Q A x z) = residualClosed Q A eta v x w z := by
  unfold unramifiedClosed residualClosed ProbeLocal.continuedCorrection markedFactor
  simp only []
  generalize coordV Q z = V at *
  generalize coordR Q A x z = R at *
  generalize coordW Q v w = W
  generalize coordD Q eta v x = D at *
  generalize coordK Q eta x w = K
  generalize (Q : ℂ)⁻¹ = q
  field_simp
  ring

/-- OpenAI's `R`-bound `‖R‖ ≤ Q^(−211/200)` is false below `27/80` at `x.re = 101/200`, for any
phase of modulus one. -/
theorem coordR_bound_sharp (Q : ℝ) (hQ : 1 < Q) (A x z : ℂ) (hA : ‖A‖ = 1)
    (hx : x.re = 101 / 200) (hz : z.re < 27 / 80) :
    Q ^ (-(211 / 200 : ℝ)) < ‖coordR Q A x z‖ := by
  have hQ0 : 0 < Q := by linarith
  rw [coordR, norm_mul, hA, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
  apply Real.rpow_lt_rpow_of_exponent_lt hQ
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, hx]
  linarith

/-- **The residual meets OpenAI's per-prime bound down to `z.re ≥ 7/40`.** Same hypotheses as
`unramifiedClosed_first_neighborhood_bound`, except `27/80` becomes `7/40`. -/
theorem residualClosed_low_bound (Q : ℝ) (A eta v x w z : ℂ) (eps : ℝ)
    (hQ : 4 ≤ Q) (hA : ‖A‖ ≤ 1) (heta : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (heps : 0 < eps) (hx : (101 / 200 : ℝ) ≤ x.re) (hz : (7 / 40 : ℝ) ≤ z.re)
    (hw : -(3 / 200 : ℝ) ≤ w.re) (hxw : 1 + eps ≤ x.re + w.re) :
    ‖residualClosed Q A eta v x w z - 1‖ ≤ 240 * Q ^ (-1 - min eps (1 / 50 : ℝ)) := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  set V := coordV Q z with hVdef
  set R := coordR Q A x z with hRdef
  set W := coordW Q v w with hWdef
  set D := coordD Q eta v x with hDdef
  set K := coordK Q eta x w with hKdef
  set T := Q ^ (-1 - min eps (1 / 50 : ℝ)) with hTdef
  have hm1 : min eps (1 / 50 : ℝ) ≤ 1 / 50 := min_le_right _ _
  have hm2 : min eps (1 / 50 : ℝ) ≤ eps := min_le_left _ _
  have hT : 0 ≤ T := Real.rpow_nonneg hQ0.le _
  have hle (a : ℝ) (ha : a ≤ -1 - min eps (1 / 50 : ℝ)) : Q ^ a ≤ T :=
    Real.rpow_le_rpow_of_exponent_le hQ1 ha
  have hprod (a b aa bb : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (haa : a ≤ Q ^ aa) (hbb : b ≤ Q ^ bb) : a * b ≤ Q ^ (aa + bb) := by
    calc a * b ≤ Q ^ aa * Q ^ bb := mul_le_mul haa hbb hb (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (aa + bb) := (Real.rpow_add hQ0 _ _).symm
  -- coordinate norms
  have hVn : ‖V‖ ≤ Q ^ (-6 * z.re) := by rw [hVdef, coordV_norm Q hQ0]
  have hRn : ‖R‖ ≤ Q ^ (4 - 6 * x.re - 6 * z.re) := coordR_norm_le Q hQ0 A x z hA
  have hWn : ‖W‖ ≤ Q ^ (-w.re) := coordW_norm_le Q hQ0 v w hv
  have hDn : ‖D‖ ≤ Q ^ (-x.re) := coordD_norm_le Q hQ0 eta v x heta hv
  have hKn : ‖K‖ ≤ Q ^ (1 - x.re - w.re) := coordK_norm_le Q hQ1 eta x w heta
  have hqn : ‖(Q : ℂ)⁻¹‖ ≤ Q ^ (-1 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, Real.rpow_neg_one]
  have hV1 : ‖V‖ ≤ 1 := hVn.trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith))
  have hDh : ‖D‖ ≤ 1 / 2 := hDn.trans (rpow_le_half Q _ hQ (by linarith))
  -- the ten monomials, each at most T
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
  -- assemble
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

/-! ## The product over primes -/

section Global
open SevenEighths.ProbeHighRowFamily HeckeFamily ProbePhysical CompletedGauss
open CanonicalRowCompletion HeckeInverseAmplification

lemma one_sub_coordD_ne (Q : ℝ) (hQ : 4 ≤ Q) (eta v x : ℂ) (he : ‖eta‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hx : (101 / 200 : ℝ) ≤ x.re) : 1 - coordD Q eta v x ≠ 0 := by
  have hD := (coordD_norm_le Q (by linarith) eta v x he hv).trans
    (rpow_le_half Q _ hQ (by linarith))
  intro h
  have : coordD Q eta v x = 1 := by linear_combination -h
  rw [this, norm_one] at hD
  linarith

/-- `residualClosed` is entire in `z`. -/
theorem residualClosed_differentiable_z (Q : ℝ) (hQ : 0 < Q) (A eta v x w : ℂ) :
    Differentiable ℂ (fun z => residualClosed Q A eta v x w z) := by
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  intro z
  unfold residualClosed coordV coordR
  simp only []
  apply DifferentiableAt.add (differentiableAt_const _)
  apply DifferentiableAt.div_const
  fun_prop (disch := exact Or.inl hQc)

/-- The residual factor at a prime (`1` on the row's primes, as in `unramifiedFactor`). -/
def residualFactor (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z : ℂ) : ℂ :=
  if P.val ∣ Ideal.span {u.val} then 1 else
    residualClosed P.val.absNorm (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val)
      (idealRowHom u.val P.val) x w z

def residualProduct (S : Finset (Ideal O)) (η : Character) (u : FreeRow) (x w z : ℂ) : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val ∉ S}, residualFactor η u P.val x w z

/-- The motive's Euler factor `(1 − R)⁻¹` at a prime. -/
def motiveFactor (η : Character) (u : FreeRow) (P : PrimeIdeal) (x z : ℂ) : ℂ :=
  if P.val ∣ Ideal.span {u.val} then 1 else
    (1 - coordR P.val.absNorm (actualAPhase η (primaryGenerator P.val)) x z)⁻¹

def motiveProduct (S : Finset (Ideal O)) (η : Character) (u : FreeRow) (x z : ℂ) : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val ∉ S}, motiveFactor η u P.val x z

theorem residualFactor_bound (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hP : 4 ≤ P.val.absNorm) (x w z : ℂ) (eps : ℝ) (heps : 0 < eps)
    (hx : (101 / 200 : ℝ) ≤ x.re) (hz : (7 / 40 : ℝ) ≤ z.re)
    (hw : -(3 / 200 : ℝ) ≤ w.re) (hxw : 1 + eps ≤ x.re + w.re) :
    ‖residualFactor η u P x w z - 1‖ ≤ firstPrimeDefectBound eps P := by
  unfold residualFactor
  split_ifs
  · simpa using firstPrimeDefectBound_nonneg eps P
  · exact residualClosed_low_bound _ _ _ _ _ _ _ _ (by exact_mod_cast hP)
      (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (idealRowHom_norm u.val _)
      heps hx hz hw hxw

theorem residualFactor_differentiable_z (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w : ℂ)
    (hP : 4 ≤ P.val.absNorm) : Differentiable ℂ (fun z => residualFactor η u P x w z) := by
  by_cases h : P.val ∣ Ideal.span {u.val}
  · simp only [residualFactor, h, ite_true]
    exact differentiable_const _
  · simp only [residualFactor, h, ite_false]
    have hQ : (4 : ℝ) ≤ (P.val.absNorm : ℝ) := by exact_mod_cast hP
    exact residualClosed_differentiable_z _ (by linarith) _ _ _ _ _

/-- **The residual product is analytic on `Re z > 7/40`**, with OpenAI's own tail `FirstTail`. -/
theorem residualProduct_analytic_z (eps : ℝ) (S : Finset (Ideal O)) (hS : FirstTail eps S)
    (η : Character) (u : FreeRow) (x w : ℂ)
    (hx : (101 / 200 : ℝ) ≤ x.re) (hw : -(3 / 200 : ℝ) ≤ w.re) (hxw : 1 + eps ≤ x.re + w.re) :
    AnalyticOnNhd ℂ (fun z => residualProduct S η u x w z) {z : ℂ | (7 / 40 : ℝ) < z.re} := by
  unfold residualProduct
  apply normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hS.summable
  · intro P
    exact (residualFactor_differentiable_z η u P.val x w
      (hS.norm_four P.val P.property)).differentiableOn.analyticOnNhd (Complex.isOpen_re_gt _)
  · intro P z hz
    exact residualFactor_bound η u P.val (hS.norm_four P.val P.property) x w z eps hS.positive
      hx (le_of_lt hz) hw hxw
  · exact hS.half

/-- On OpenAI's region each unramified factor splits as residual times motive factor. -/
theorem unramifiedFactor_split (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hP : 4 ≤ P.val.absNorm) (x w z : ℂ)
    (hx : (101 / 200 : ℝ) ≤ x.re) (hz : (27 / 80 : ℝ) < z.re) :
    unramifiedFactor η u P x w z = residualFactor η u P x w z * motiveFactor η u P x z := by
  unfold unramifiedFactor residualFactor motiveFactor idealUnramifiedCorrection
  split_ifs
  · simp
  · have hQ : (4 : ℝ) ≤ (P.val.absNorm : ℝ) := by exact_mod_cast hP
    set Q : ℝ := (P.val.absNorm : ℝ)
    have hQ0 : 0 < Q := by linarith
    have hQ1 : 1 ≤ Q := by linarith
    have hA := actualAPhase_norm_le_one η (primaryGenerator P.val)
    have hRn : ‖coordR Q (actualAPhase η (primaryGenerator P.val)) x z‖ ≤ 1 / 2 :=
      (coordR_norm_le Q hQ0 _ x z hA).trans (rpow_le_half Q _ hQ (by linarith))
    have hVn : ‖coordV Q z‖ ≤ 1 / 2 := by
      rw [coordV_norm Q hQ0]; exact rpow_le_half Q _ hQ (by linarith)
    have hne (c : ℂ) (hc : ‖c‖ ≤ 1 / 2) : 1 - c ≠ 0 := by
      intro h
      have : c = 1 := by linear_combination -h
      rw [this, norm_one] at hc
      linarith
    have hR := hne _ hRn
    have key := unramifiedClosed_mul_one_sub_R Q (actualAPhase η (primaryGenerator P.val))
      (idealCoeff η P.val) (idealRowHom u.val P.val) x w z (hne _ hVn) hR
      (one_sub_coordD_ne Q hQ _ _ x (idealCoeff_norm_le_one η _) (idealRowHom_norm u.val _) hx)
    rw [← key, mul_assoc, mul_inv_cancel₀ hR, mul_one]

lemma multipliable_of_bound {ι : Type*} (F : ι → ℂ) (b : ι → ℝ) (hb : Summable b)
    (h : ∀ i, ‖F i - 1‖ ≤ b i) : Multipliable F := by
  have hs : Summable (fun i => F i - 1) := Summable.of_norm_bounded hb h
  simpa using Complex.multipliable_one_add_of_summable hs

/-- **On OpenAI's region, OpenAI's product is the residual product times the motive product.** -/
theorem unramifiedProduct_eq_mul (eps : ℝ) (S : Finset (Ideal O)) (hS : FirstTail eps S)
    (η : Character) (u : FreeRow) (x w z : ℂ)
    (hx : (101 / 200 : ℝ) ≤ x.re) (hw : -(3 / 200 : ℝ) ≤ w.re) (hxw : 1 + eps ≤ x.re + w.re)
    (hz : (27 / 80 : ℝ) < z.re) :
    unramifiedProduct S η u x w z = residualProduct S η u x w z * motiveProduct S η u x z := by
  unfold unramifiedProduct residualProduct motiveProduct
  have hres : Multipliable (fun P : {P : PrimeIdeal // P.val ∉ S} =>
      residualFactor η u P.val x w z) :=
    multipliable_of_bound _ _ hS.summable (fun P => residualFactor_bound η u P.val
      (hS.norm_four P.val P.property) x w z eps hS.positive hx (by linarith) hw hxw)
  have hmot : Multipliable (fun P : {P : PrimeIdeal // P.val ∉ S} => motiveFactor η u P.val x z) := by
    apply multipliable_of_bound _ _ hS.summable
    intro P
    unfold motiveFactor
    split_ifs
    · simpa using firstPrimeDefectBound_nonneg eps P.val
    · have hQ : (4 : ℝ) ≤ (P.val.val.absNorm : ℝ) := by exact_mod_cast hS.norm_four P.val P.property
      set Q : ℝ := (P.val.val.absNorm : ℝ)
      have hQ0 : 0 < Q := by linarith
      have hQ1 : 1 ≤ Q := by linarith
      set R := coordR Q (actualAPhase η (primaryGenerator P.val.val)) x z
      have hRn : ‖R‖ ≤ Q ^ (-(211 / 200 : ℝ)) :=
        (coordR_norm_le Q hQ0 _ x z (actualAPhase_norm_le_one η _)).trans
          (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))
      have hRh : ‖R‖ ≤ 1 / 2 := hRn.trans (rpow_le_half Q _ hQ (by norm_num))
      have hden : 1 / 2 ≤ ‖1 - R‖ := by
        have h := norm_sub_norm_le (1 : ℂ) R
        rw [norm_one] at h
        linarith
      have hR1 : 1 - R ≠ 0 := by
        intro h; rw [h, norm_zero] at hden; linarith
      have he : (1 - R)⁻¹ - 1 = R / (1 - R) := by field_simp; ring
      rw [he, norm_div]
      have hT : Q ^ (-(211 / 200 : ℝ)) ≤ Q ^ (-1 - min eps (1 / 50 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by have := min_le_right eps (1 / 50 : ℝ); linarith)
      unfold firstPrimeDefectBound
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg R, Real.rpow_nonneg hQ0.le (-1 - min eps (1 / 50 : ℝ))]
  rw [← hres.tprod_mul hmot]
  congr 1
  funext P
  exact unramifiedFactor_split η u P.val (hS.norm_four P.val P.property) x w z hx hz

/-- The motive product continues analytically to `Re z > 7/40`. By
`Bridge.MotiveEuler.actualAPhase_unit` the product is the partial Hecke L-function
`L_S(λ̄η⁶, 6x + 6z − 4)` of a character with infinity type 6, so this is Hecke's theorem
(classical, not formalized). -/
def MotiveContinuation (S : Finset (Ideal O)) (η : Character) (u : FreeRow) (x : ℂ) : Prop :=
  ∃ M : ℂ → ℂ, AnalyticOnNhd ℂ M {z : ℂ | (7 / 40 : ℝ) < z.re} ∧
    ∀ z : ℂ, (27 / 80 : ℝ) < z.re → M z = motiveProduct S η u x z

/-- **OpenAI's unramified product continues from `Re z > 27/80` to `Re z > 7/40`**, given only
the motive's continuation. -/
theorem unramifiedProduct_continues_low_z (eps : ℝ) (S : Finset (Ideal O)) (hS : FirstTail eps S)
    (η : Character) (u : FreeRow) (x w : ℂ)
    (hx : (101 / 200 : ℝ) ≤ x.re) (hw : -(3 / 200 : ℝ) ≤ w.re) (hxw : 1 + eps ≤ x.re + w.re)
    (hM : MotiveContinuation S η u x) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z : ℂ | (7 / 40 : ℝ) < z.re} ∧
      ∀ z : ℂ, (27 / 80 : ℝ) < z.re → F z = unramifiedProduct S η u x w z := by
  obtain ⟨M, hMa, hMeq⟩ := hM
  refine ⟨fun z => residualProduct S η u x w z * M z,
    (residualProduct_analytic_z eps S hS η u x w hx hw hxw).mul hMa, ?_⟩
  intro z hz
  show residualProduct S η u x w z * M z = _
  rw [hMeq z hz, unramifiedProduct_eq_mul eps S hS η u x w z hx hw hxw hz]

end Global

end Bridge.LowContour

end

end OAI
