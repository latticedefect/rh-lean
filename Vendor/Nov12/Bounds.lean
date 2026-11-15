-- VENDORED from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds): the module laid out at Gate A as Plans.Nov12.Bounds, minus the
-- declarations frozen in ['Def_U63_Bounds'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov12.LevelTwoForm
import Vendor.Nov08.ConnesQuadArchLevy
import Definitions.Def_U63_Bounds
import Definitions.Def_U63_LevelTwoForm

-- rh-lean's own. Builds on `LevelTwoForm` (this folder).
/-!
# Analytic bounds for the diagonal of the level-2 form

The diagonal entries of the door's form at level 2 in the basis of period `2L` (`form_two_ge`) are `c_L + W_k/2 + p_k`. Here:
the Lévy weight is `w(y) = 1/(2 sinh(y/2)) + 1/(2 cosh(y/2))` (`levyW_eq`), so `1/y + 1/2 − y/24 − y²/16 ≤ w(y)` for
`0 < y ≤ 2` (`levyW_ge`) and `w(y) ≤ 1/y + 1/2 − y/26` for `0 < y ≤ 1` (`levyW_le`); with `Cin(z) = ∫₀^z (1 − cos s)/s ds`
(monotone, `Cin_mono`), `W_k ≥ Cin(πk) + R_k` (`levyCos_ge`, `R_k` the closed integral of the polynomial part,
`integral_rho_one_sub_cos`); `Cin` has the Taylor lower bound `cinLow` (`Cin_ge`); the pole entries are
`p_k = 4 sinh(L/2) (−1)^k / (1 + 4(πk/L)²)` (`poleCos_eq`); and `c_L` is bounded through the exponential series of `w`
(`integral_levyW_Ioi_ge`, `integral_levyW_Ioi_le`). On the path: these turn the diagonal lower bound into numbers.
-/

set_option autoImplicit false
noncomputable section

namespace RH.DoorH3

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Real

/-! ## The Lévy weight -/

/-- `w(y) = 1/(2 sinh(y/2)) + 1/(2 cosh(y/2))` for `y > 0`. -/
lemma levyW_eq_vendored {y : ℝ} (hy : 0 < y) : levyW y = 1 / (2 * sinh (y / 2)) + 1 / (2 * cosh (y / 2)) := by
  have hs : 0 < sinh (y / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc : 0 < cosh (y / 2) := Real.cosh_pos _
  set E := exp (y / 2) with hE
  have hE0 : 0 < E := exp_pos _
  have h1 : exp (-y / 2) = E⁻¹ := by rw [hE, ← exp_neg]; ring_nf
  have h2 : exp (-2 * y) = (E ^ 4)⁻¹ := by
    rw [hE, ← exp_nat_mul, ← exp_neg]; ring_nf
  have hsE : sinh (y / 2) = (E - E⁻¹) / 2 := by rw [sinh_eq, hE, ← exp_neg]
  have hcE : cosh (y / 2) = (E + E⁻¹) / 2 := by rw [cosh_eq, hE, ← exp_neg]
  have hE1 : 1 < E := by rw [hE]; exact one_lt_exp_iff.mpr (by linarith)
  have hd : E ^ 4 - 1 ≠ 0 := by
    have : 1 < E ^ 4 := one_lt_pow₀ hE1 (by norm_num)
    linarith
  unfold levyW
  rw [h1, h2, hsE, hcE]
  have hE2 : E ^ 2 - 1 ≠ 0 := by
    have : 1 < E ^ 2 := one_lt_pow₀ hE1 (by norm_num)
    linarith
  have hE3 : E ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `sinh u ≤ u + u³/6 + u⁵/100` for `0 ≤ u ≤ 1`, from the exponential series with remainder. -/
lemma sinh_le_poly_vendored {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 100 := by
  have h1 := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu0]; exact hu1) (n := 5) (by norm_num)
  have h2 := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hu0] at h1 h2
  rw [sinh_eq]
  norm_num at h1 h2
  have := (abs_le.mp h1).2
  have := (abs_le.mp h2).1
  nlinarith

/-- `u + u³/6 ≤ sinh u` for `u ≥ 0`, from the series of `sinh`. -/
lemma poly_le_sinh_vendored {u : ℝ} (hu0 : 0 ≤ u) : u + u ^ 3 / 6 ≤ sinh u := by
  have h := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity) (Real.hasSum_sinh u)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  linarith

/-- **Lower bound for the Lévy weight.** `1/y + 1/2 − y/24 − y²/16 ≤ w(y)` for `0 < y ≤ 2`. On the path: `W_k ≥ Cin(πk)
+ ∫(1/2 − y/24 − y²/16)(1 − cos)`. -/
lemma levyW_ge_vendored {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) : 1 / y + (1 / 2 - y / 24 - y ^ 2 / 16) ≤ levyW y := by
  rw [levyW_eq_vendored hy]
  set u := y / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu1 : u ≤ 1 := by rw [hu]; linarith
  have hs := sinh_le_poly_vendored hu0.le hu1
  have hs0 : 0 < sinh u := Real.sinh_pos_iff.mpr hu0
  -- `1/(2 sinh u) ≥ (6 − u²)/(12u)`
  have hA : (6 - u ^ 2) / (12 * u) ≤ 1 / (2 * sinh u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : sinh u * (6 - u ^ 2) ≤ 6 * u := by
      have h6 : 0 ≤ 6 - u ^ 2 := by nlinarith
      calc sinh u * (6 - u ^ 2) ≤ (u + u ^ 3 / 6 + u ^ 5 / 100) * (6 - u ^ 2) :=
            mul_le_mul_of_nonneg_right hs h6
        _ ≤ 6 * u := by nlinarith [pow_pos hu0 5, pow_pos hu0 7]
    nlinarith
  -- `1/(2 cosh u) ≥ 1/2 − u²/4`
  have hB : 1 / 2 - u ^ 2 / 4 ≤ 1 / (2 * cosh u) := by
    have hc := Real.cosh_le_exp_half_sq u
    have hc0 : 0 < cosh u := Real.cosh_pos u
    have he : 1 - u ^ 2 / 2 ≤ exp (-(u ^ 2 / 2)) := by
      have := Real.add_one_le_exp (-(u ^ 2 / 2)); linarith
    have hinv : exp (-(u ^ 2 / 2)) ≤ 1 / cosh u := by
      rw [exp_neg, one_div]
      exact inv_anti₀ hc0 hc
    have : 1 / (2 * cosh u) = (1 / 2) * (1 / cosh u) := by field_simp
    rw [this]
    nlinarith
  have e1 : 1 / y = 1 / (2 * u) := by rw [hu]; ring_nf
  have e2 : (6 - u ^ 2) / (12 * u) = 1 / (2 * u) - u / 12 := by field_simp; ring
  rw [e1]
  have : y = 2 * u := by rw [hu]; ring
  rw [this]
  nlinarith

/-- **Upper bound for the Lévy weight.** `w(y) ≤ 1/y + 1/2 − y/26` for `0 < y ≤ 1`. On the path: an upper bound for the
energy of an explicit even trial vector. -/
lemma levyW_le_vendored {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : levyW y ≤ 1 / y + (1 / 2 - y / 26) := by
  rw [levyW_eq_vendored hy]
  set u := y / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu1 : u ≤ 1 / 2 := by rw [hu]; linarith
  have hs := poly_le_sinh_vendored hu0.le
  have hs0 : 0 < sinh u := Real.sinh_pos_iff.mpr hu0
  have hA : 1 / (2 * sinh u) ≤ 1 / (2 * u) - u / 13 := by
    have hd : 0 < 13 - 2 * u ^ 2 := by nlinarith
    have e : 1 / (2 * u) - u / 13 = (13 - 2 * u ^ 2) / (26 * u) := by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 26 * u ≤ sinh u * (2 * (13 - 2 * u ^ 2)) := by
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      calc 26 * u ≤ (u + u ^ 3 / 6) * (2 * (13 - 2 * u ^ 2)) := by
            nlinarith [mul_nonneg (pow_pos hu0 3).le (sub_nonneg.mpr hu2)]
        _ ≤ sinh u * (2 * (13 - 2 * u ^ 2)) := mul_le_mul_of_nonneg_right hs (by linarith)
    linarith
  have hB : 1 / (2 * cosh u) ≤ 1 / 2 := by
    have := Real.one_le_cosh u
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have e1 : 1 / y = 1 / (2 * u) := by rw [hu]; ring_nf
  rw [e1]
  have : y / 26 = u / 13 := by rw [hu]; ring
  rw [this]
  linarith

/-! ## `Cin(z) = ∫₀^z (1 − cos s)/s ds` -/




lemma abs_one_sub_cos_div_le_vendored (s : ℝ) : |(1 - cos s) / s| ≤ |s| / 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [abs_div, abs_of_nonneg (one_sub_cos_nonneg_vendored s), div_le_div_iff₀ (abs_pos.mpr hs) (by norm_num)]
  have := Real.one_sub_sq_div_two_le_cos (x := s)
  have h2 : s ^ 2 = |s| * |s| := by rw [← sq_abs, sq]
  nlinarith [abs_nonneg s]

lemma intervalIntegrable_cin_vendored {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    IntervalIntegrable (fun s => (1 - cos s) / s) volume a b := by
  refine intervalIntegrable_of_bound_vendored (C := b / 2) ((measurable_const.sub measurable_cos).div measurable_id) hab
    fun s hs => ?_
  refine (abs_one_sub_cos_div_le_vendored s).trans ?_
  rw [abs_of_nonneg (by linarith [hs.1])]
  linarith [hs.2]

/-- `Cin` is monotone on `[0, ∞)`. -/
lemma Cin_mono_vendored {z₁ z₂ : ℝ} (h0 : 0 ≤ z₁) (h : z₁ ≤ z₂) : Cin z₁ ≤ Cin z₂ := by
  unfold Cin
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_cin_vendored h0 le_rfl)
    (intervalIntegrable_cin_vendored h h0)]
  have : 0 ≤ ∫ s in z₁..z₂, (1 - cos s) / s :=
    intervalIntegral.integral_nonneg h fun s hs => div_nonneg (one_sub_cos_nonneg_vendored s) (by linarith [hs.1])
  linarith

/-- `∫₀ᴸ (1 − cos(ωy))/y dy = Cin(ωL)` for `ω > 0`. -/
lemma integral_one_sub_cos_div_vendored {L ω : ℝ} (hω : 0 < ω) :
    ∫ y in (0:ℝ)..L, (1 - cos (ω * y)) / y = Cin (ω * L) := by
  unfold Cin
  have h := intervalIntegral.integral_comp_mul_left (fun s => (1 - cos s) / s) (a := 0) (b := L) hω.ne'
  simp only [mul_zero] at h
  calc ∫ y in (0:ℝ)..L, (1 - cos (ω * y)) / y = ∫ y in (0:ℝ)..L, ω * ((1 - cos (ω * y)) / (ω * y)) := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        · field_simp
    _ = ω * (ω⁻¹ • ∫ s in (0:ℝ)..ω * L, (1 - cos s) / s) := by rw [intervalIntegral.integral_const_mul, h]
    _ = ∫ s in (0:ℝ)..ω * L, (1 - cos s) / s := by rw [smul_eq_mul]; field_simp

/-! ## The Taylor lower bound for `Cin` -/




lemma pow_two_mul_I'_vendored (M : ℕ) (x : ℝ) :
    ((x : ℂ) * Complex.I) ^ (2 * M) = (((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]
  push_cast
  rw [pow_mul, ← mul_pow]
  ring_nf

lemma cosT_eq_re_vendored (M : ℕ) (x : ℝ) :
    cosT M x = (∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
  induction M with
  | zero => simp [cosT]
  | succ M ih =>
    have e : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, Complex.add_re, ← ih]
    have h1 : (((x : ℂ) * Complex.I) ^ (2 * M) / ((2 * M).factorial : ℂ)).re
        = (-1 : ℝ) ^ M * x ^ (2 * M) / ((2 * M).factorial : ℝ) := by
      rw [pow_two_mul_I'_vendored]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    have h2 : (((x : ℂ) * Complex.I) ^ (2 * M + 1) / ((2 * M + 1).factorial : ℂ)).re = 0 := by
      rw [pow_succ, pow_two_mul_I'_vendored]
      have : ((((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) * ((x : ℂ) * Complex.I) / (((2 * M + 1).factorial : ℕ) : ℂ))
          = ((((-1 : ℝ) ^ M * x ^ (2 * M) * x / ((2 * M + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [h2, h1]
    simp only [cosT, Finset.sum_range_succ]
    ring

/-- Taylor remainder for cosine: `|cos x − cosT M x| ≤ 2|x|^{2M}/(2M)!` for `|x| ≤ M`. -/
lemma cosT_bound_vendored (M : ℕ) (x : ℝ) (hx : |x| ≤ M) :
    |cos x - cosT M x| ≤ 2 * (|x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * M) (by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith)
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
  have h1 : cos x - cosT M x
      = ((Complex.exp ((x : ℂ) * Complex.I)) - ∑ m ∈ Finset.range (2 * M),
          ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
    rw [cosT_eq_re_vendored, Complex.sub_re, Complex.exp_ofReal_mul_I_re]
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans (hb.trans (le_of_eq ?_))
  ring







lemma cosT_succ_split_vendored (M : ℕ) (s : ℝ) (hM : 1 ≤ M) :
    1 - cosT M s = -∑ m ∈ Finset.range (M - 1), (-1 : ℝ) ^ (m + 1) * s ^ (2 * (m + 1)) /
      ((2 * (m + 1)).factorial : ℝ) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  simp only [cosT, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  simp

lemma cinPoly_le_vendored {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    cinPoly M s ≤ (1 - cos s) / s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs
  · simp only [cinPoly, div_zero]
    have h2 : 2 * M - 1 ≠ 0 := by omega
    simp [zero_pow h2]
  have hb := cosT_bound_vendored M s (by rw [abs_of_nonneg hs0]; exact hsM)
  rw [abs_of_nonneg hs0] at hb
  have hle : 1 - cosT M s - 2 * (s ^ (2 * M) / ((2 * M).factorial : ℝ)) ≤ 1 - cos s := by
    linarith [(abs_le.mp hb).2]
  rw [le_div_iff₀ hs]
  refine le_trans (le_of_eq ?_) hle
  rw [cosT_succ_split_vendored M s hM, cinPoly, sub_mul, Finset.sum_mul]
  have hpow : s ^ (2 * M - 1) * s = s ^ (2 * M) := by
    rw [← pow_succ]; congr 1; omega
  have e : ∀ m ∈ Finset.range (M - 1), (-1 : ℝ) ^ m * s ^ (2 * m + 1) / ((2 * m + 2).factorial : ℝ) * s
      = -((-1 : ℝ) ^ (m + 1) * s ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) := by
    intro m _
    have : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [this, pow_succ, pow_succ (s), show 2 * m + 2 = 2 * m + 1 + 1 by ring, pow_succ]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
  rw [show 2 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ) * s = 2 * (s ^ (2 * M - 1) * s) / ((2 * M).factorial : ℝ)
    by ring, hpow]
  ring

lemma integral_cinPoly_vendored {M : ℕ} (hM : 1 ≤ M) (z : ℝ) : ∫ s in (0:ℝ)..z, cinPoly M s = cinLow M z := by
  unfold cinPoly cinLow
  have hc : ∀ m : ℕ, IntervalIntegrable (fun s : ℝ => (-1 : ℝ) ^ m * s ^ (2 * m + 1) / ((2 * m + 2).factorial : ℝ))
      volume 0 z := fun m =>
    (by fun_prop : Continuous fun s : ℝ => (-1 : ℝ) ^ m * s ^ (2 * m + 1) / ((2 * m + 2).factorial : ℝ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (intervalIntegrable_fun_sum_vendored _ fun m _ => hc m)
    ((by fun_prop : Continuous fun s : ℝ => 2 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_finsetSum fun m _ => hc m]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
      show 2 * m + 1 + 1 = 2 * m + 2 by ring, zero_pow (by omega), sub_zero]
    push_cast
    have hf : (0:ℝ) < ((2 * m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    have h1 : 2 * M - 1 + 1 = 2 * M := by omega
    rw [h1, zero_pow (by omega), sub_zero]
    have h2 : ((2 * M - 1 : ℕ) : ℝ) + 1 = 2 * M := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2]
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    have hf : (0:ℝ) < ((2 * M).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp

/-- **Taylor lower bound for `Cin`.** For `1 ≤ M` and `0 ≤ z ≤ M`, `cinLow M z ≤ Cin z`. -/
lemma Cin_ge_vendored {M : ℕ} (hM : 1 ≤ M) {z : ℝ} (hz0 : 0 ≤ z) (hzM : z ≤ M) : cinLow M z ≤ Cin z := by
  rw [← integral_cinPoly_vendored hM z]
  unfold Cin
  refine intervalIntegral.integral_mono_on hz0
    ((by unfold cinPoly; fun_prop : Continuous (cinPoly M)).intervalIntegrable _ _)
    (intervalIntegrable_cin_vendored hz0 le_rfl) fun s hs => cinPoly_le_vendored hM hs.1 (hs.2.trans hzM)

/-! ## `W_k ≥ Cin(πk) + R_k` -/

/-- `R(ω) = ∫₀ᴸ (1/2 − y/24 − y²/16)(1 − cos(ωy)) dy` when `sin(ωL) = 0`, `cos(ωL) = σ`:
`L/2 − L²/48 − L³/48 − (1/24 − (1/24 + L/8)σ)/ω²`. -/
lemma integral_rho_one_sub_cos_vendored {L ω σ : ℝ} (hω : ω ≠ 0) (hs : sin (ω * L) = 0) (hc : cos (ω * L) = σ) :
    ∫ y in (0:ℝ)..L, (1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y))
      = L / 2 - L ^ 2 / 48 - L ^ 3 / 48 - (1 / 24 - (1 / 24 + L / 8) * σ) / ω ^ 2 := by
  set p : ℝ → ℝ := fun y => 1 / 2 - y / 24 - y ^ 2 / 16
  -- antiderivative of `p(y)(1 − cos ωy)`
  set G : ℝ → ℝ := fun y => (y / 2 - y ^ 2 / 48 - y ^ 3 / 48)
    - (p y * sin (ω * y) / ω + (-(1 / 24) - y / 8) * cos (ω * y) / ω ^ 2 + (1 / 8) * sin (ω * y) / ω ^ 3)
  have hG : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt G ((1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y))) y := by
    intro y _
    have hl : HasDerivAt (fun y : ℝ => ω * y) ω y := by simpa using (hasDerivAt_id y).const_mul ω
    have hs1 := hl.sin
    have hc1 := hl.cos
    have hid := hasDerivAt_id' (x := y)
    have hp : HasDerivAt p (-(1 / 24) - y / 8) y :=
      (((hasDerivAt_const y (1 / 2 : ℝ)).sub (hid.div_const 24)).sub ((hid.pow 2).div_const 16)).congr_deriv
        (by norm_num; ring)
    have hq : HasDerivAt (fun y : ℝ => -(1 / 24 : ℝ) - y / 8) (-(1 / 8)) y :=
      ((hasDerivAt_const y (-(1 / 24) : ℝ)).sub (hid.div_const 8)).congr_deriv (by norm_num)
    have hpoly : HasDerivAt (fun y : ℝ => y / 2 - y ^ 2 / 48 - y ^ 3 / 48) (1 / 2 - y / 24 - y ^ 2 / 16) y :=
      (((hid.div_const 2).sub ((hid.pow 2).div_const 48)).sub ((hid.pow 3).div_const 48)).congr_deriv
        (by norm_num; ring)
    have hall := hpoly.sub ((((hp.mul hs1).div_const ω).add ((hq.mul hc1).div_const (ω ^ 2))).add
      ((hs1.const_mul (1 / 8)).div_const (ω ^ 3)))
    refine hall.congr_deriv ?_
    simp only [p]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous fun y : ℝ => (1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y))).intervalIntegrable _ _)]
  simp only [G, p, hs, hc, mul_zero, sin_zero, cos_zero]
  field_simp
  ring

/-- **The Lévy entries are at least `Cin(πk) + R_k`.** For `k ≠ 0` and `L = log 2`,
`Cin(π|k|) + L/2 − L²/48 − L³/48 − (1/24 − (1/24 + L/8)(−1)^k) L²/(π²k²) ≤ W_k`. -/
lemma levyCos_ge_vendored {k : ℤ} (hk : k ≠ 0) :
    Cin (π * |(k : ℝ)|) + (Real.log 2 / 2 - Real.log 2 ^ 2 / 48 - Real.log 2 ^ 3 / 48
      - (1 / 24 - (1 / 24 + Real.log 2 / 8) * (-1 : ℝ) ^ k) / (π * k / Real.log 2) ^ 2)
      ≤ levyCos (Real.log 2) k := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos one_lt_two
  have hL2 : L ≤ 2 := by have := Real.log_two_lt_d9; rw [hLdef]; linarith
  set ω := π * |(k : ℝ)| / L with hω
  have hk' : (0:ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hcos : ∀ y, cos (π * k * y / L) = cos (ω * y) := by
    intro y
    rcases abs_cases (k : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hω, h]; ring_nf
    · rw [hω, h, ← Real.cos_neg]; ring_nf
  unfold levyCos
  simp_rw [hcos]
  have hint1 : IntervalIntegrable (fun y => (1 - cos (ω * y)) / y) volume 0 L := by
    refine intervalIntegrable_of_bound_vendored (f := fun y => (1 - cos (ω * y)) / y) (C := ω ^ 2 * L / 2)
      ((measurable_const.sub (measurable_cos.comp (measurable_const_mul ω))).div measurable_id) hL.le
      fun y hy => ?_
    have hy0 : 0 < y := hy.1
    have h1 := one_sub_cos_nonneg_vendored (ω * y)
    have h2 : 1 - cos (ω * y) ≤ (ω * y) ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := ω * y)]
    rw [abs_of_nonneg (div_nonneg h1 hy0.le), div_le_iff₀ hy0]
    have : (ω * y) ^ 2 / 2 ≤ ω ^ 2 * L / 2 * y := by
      have := hy.2
      have hω2 : 0 ≤ ω ^ 2 := sq_nonneg ω
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hω2 hy0.le)]
    linarith
  have hint2 : IntervalIntegrable (fun y => (1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y))) volume 0 L :=
    (by fun_prop : Continuous fun y : ℝ => (1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y))).intervalIntegrable _ _
  have hmono : ∫ y in (0:ℝ)..L, ((1 - cos (ω * y)) / y + (1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y)))
      ≤ ∫ y in (0:ℝ)..L, levyW y * (1 - cos (ω * y)) := by
    refine intervalIntegral.integral_mono_on hL.le (hint1.add hint2)
      (intervalIntegrable_levyW_one_sub_cos_vendored hL ω) fun y hy => ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp
    have h := levyW_ge_vendored hy0 (hy.2.trans hL2)
    have hc := one_sub_cos_nonneg_vendored (ω * y)
    have : (1 - cos (ω * y)) / y + (1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y))
        = (1 / y + (1 / 2 - y / 24 - y ^ 2 / 16)) * (1 - cos (ω * y)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h hc
  rw [intervalIntegral.integral_add hint1 hint2, integral_one_sub_cos_div_vendored hω0] at hmono
  have hωL : ω * L = π * |(k : ℝ)| := by rw [hω]; field_simp
  have hsin : sin (ω * L) = 0 := by
    rw [hωL]
    rcases abs_cases (k : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_comm]; exact_mod_cast Real.sin_int_mul_pi k
    · rw [h, mul_neg, Real.sin_neg, mul_comm]; simp [Real.sin_int_mul_pi k]
  have hcosL : cos (ω * L) = (-1 : ℝ) ^ k := by
    rw [hωL]
    rcases abs_cases (k : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_comm]; exact_mod_cast Real.cos_int_mul_pi k
    · rw [h, mul_neg, Real.cos_neg, mul_comm]; exact_mod_cast Real.cos_int_mul_pi k
  rw [integral_rho_one_sub_cos_vendored hω0.ne' hsin hcosL, hωL] at hmono
  have hω2 : ω ^ 2 = (π * k / L) ^ 2 := by
    rw [hω, div_pow, div_pow, mul_pow, mul_pow, sq_abs]
  rw [← hω2]
  linarith

/-! ## The pole entries -/

/-- **The pole entries in closed form.** `p_k = 4 sinh(L/2) (−1)^k / (1 + 4(πk/L)²)` for `L > 0`. -/
lemma poleCos_eq_vendored {L : ℝ} (hL : 0 < L) (k : ℤ) :
    poleCos L k = 4 * sinh (L / 2) * (-1 : ℝ) ^ k / (1 + 4 * (π * k / L) ^ 2) := by
  set ω := π * k / L with hω
  have hd : 0 < 1 + 4 * ω ^ 2 := by positivity
  set G : ℝ → ℝ := fun y => 4 * (sinh (y / 2) * cos (ω * y) + 2 * ω * cosh (y / 2) * sin (ω * y)) /
    (1 + 4 * ω ^ 2)
  have hG : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt G (2 * cosh (y / 2) * cos (π * k * y / L)) y := by
    intro y _
    have hy2 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) y := by simpa using (hasDerivAt_id y).div_const 2
    have hsh := hy2.sinh
    have hch := hy2.cosh
    have hl : HasDerivAt (fun y : ℝ => ω * y) ω y := by simpa using (hasDerivAt_id y).const_mul ω
    have hs1 := hl.sin
    have hc1 := hl.cos
    have hall := (((hsh.mul hc1).add ((hch.const_mul (2 * ω)).mul hs1)).const_mul 4).div_const (1 + 4 * ω ^ 2)
    refine hall.congr_deriv ?_
    have : π * k * y / L = ω * y := by rw [hω]; ring
    rw [this]
    field_simp
    ring
  unfold poleCos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous fun y : ℝ => 2 * cosh (y / 2) * cos (π * k * y / L)).intervalIntegrable _ _)]
  have hωL : ω * L = k * π := by rw [hω]; field_simp
  simp only [G, hωL, Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, sinh_zero, sin_zero, zero_div,
    zero_mul, add_zero, sub_zero]
  ring

/-! ## The constant `c_L` -/




lemma levyHead_le_vendored {u : ℝ} (hu : 0 < u) : levyHead u ≤ levyW u :=
  sum_le_hasSum (Finset.range 4) (fun n _ => by positivity) (levyW_hasSum_vendored hu)

/-- `w(u) ≤ Σ_{n<4} 2e^{−(2n+½)u} + (8/3) e^{−(17/2)u}` for `u ≥ log 2` (the tail of the series is at most `4/3` of its
first term since `e^{−2u} ≤ 1/4`). -/
lemma levyW_le_head_vendored {u : ℝ} (hu : Real.log 2 ≤ u) :
    levyW u ≤ levyHead u + (8 / 3) * exp (-(2 * (4:ℝ) + 1 / 2) * u) := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.log_pos one_lt_two) hu
  set q := exp (-2 * u) with hq
  have hq0 : 0 < q := exp_pos _
  have hq4 : q ≤ 1 / 4 := by
    rw [hq]
    have : exp (-2 * u) ≤ exp (-2 * Real.log 2) := exp_le_exp.mpr (by linarith)
    have e : exp (-2 * Real.log 2) = 1 / 4 := by
      rw [show -2 * Real.log 2 = -(2 * Real.log 2) by ring, exp_neg, ← Real.log_rpow (by norm_num),
        Real.exp_log (by norm_num)]; norm_num
    linarith
  set e := exp (-u / 2) with he
  have he0 : 0 < e := exp_pos _
  have hk : ∀ j : ℕ, exp (-(2 * (j : ℝ) + 1 / 2) * u) = e * q ^ j := by
    intro j
    rw [he, hq, ← exp_nat_mul, ← exp_add]; congr 1; ring
  have h4 : exp (-(2 * (4:ℝ) + 1 / 2) * u) = e * q ^ 4 := by exact_mod_cast hk 4
  unfold levyHead
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hk, h4]
  unfold levyW
  rw [← he, ← hq]
  have hd : 0 < 1 - q := by linarith
  rw [div_le_iff₀ hd]
  nlinarith [pow_pos hq0 4, pow_pos hq0 5, mul_pos he0 (pow_pos hq0 4), mul_pos he0 (pow_pos hq0 5)]

lemma exp_neg_half_log_two_vendored : exp (-(1 / 2) * Real.log 2) = (Real.sqrt 2)⁻¹ := by
  rw [show -(1 / 2) * Real.log 2 = -(Real.log 2 / 2) by ring, exp_neg, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by norm_num)]
  ring_nf

lemma integral_exp_Ioi_log_two_vendored {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (Real.log 2), exp (-c * u) = exp (-c * Real.log 2) / c := by
  rw [integral_exp_mul_Ioi (by linarith) (Real.log 2)]
  field_simp

lemma exp_mul_log_two_vendored (j : ℕ) :
    exp (-(2 * (j : ℝ) + 1 / 2) * Real.log 2) = (Real.sqrt 2)⁻¹ * (1 / 4) ^ j := by
  have : -(2 * (j : ℝ) + 1 / 2) * Real.log 2 = -(1 / 2) * Real.log 2 + j * (-2 * Real.log 2) := by ring
  rw [this, exp_add, exp_neg_half_log_two_vendored, exp_nat_mul]
  congr 1
  rw [show -2 * Real.log 2 = -(2 * Real.log 2) by ring, exp_neg, ← Real.log_rpow (by norm_num),
    Real.exp_log (by norm_num)]
  norm_num

lemma integrableOn_exp_Ioi_vendored (c a : ℝ) (hc : 0 < c) :
    IntegrableOn (fun u => a * exp (-c * u)) (Set.Ioi (Real.log 2)) :=
  (exp_neg_integrableOn_Ioi (Real.log 2) (b := c) hc).const_mul a

lemma integral_levyHead_vendored :
    ∫ u in Set.Ioi (Real.log 2), levyHead u = 2 * (Real.sqrt 2)⁻¹ * (2 + 1 / 10 + 1 / 72 + 1 / 416) := by
  unfold levyHead
  rw [integral_finsetSum _ fun n _ => integrableOn_exp_Ioi_vendored _ 2 (by positivity)]
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun n _ => by rw [integral_exp_Ioi_log_two_vendored (by positivity), exp_mul_log_two_vendored]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- **Lower bound for `∫_L^∞ w`.** `2/√2 · (2 + 1/10 + 1/72 + 1/416) ≤ ∫_{log 2}^∞ w`, from the first four exponential terms
of `w`. -/
lemma integral_levyW_Ioi_ge_vendored :
    2 * (Real.sqrt 2)⁻¹ * (2 + 1 / 10 + 1 / 72 + 1 / 416) ≤ ∫ u in Set.Ioi (Real.log 2), levyW u := by
  have hL := Real.log_pos one_lt_two
  rw [← integral_levyHead_vendored]
  refine setIntegral_mono_on (integrable_finsetSum _ fun n _ => integrableOn_exp_Ioi_vendored _ 2 (by positivity))
    (integrableOn_levyW_Ioi hL) measurableSet_Ioi fun u hu => levyHead_le_vendored (hL.trans hu)

/-- **Upper bound for `∫_L^∞ w`.** `∫_{log 2}^∞ w ≤ 2/√2 · (2 + 1/10 + 1/72 + 1/416) + (8/3)(1/√2)(1/256)/(17/2)`. -/
lemma integral_levyW_Ioi_le_vendored :
    ∫ u in Set.Ioi (Real.log 2), levyW u
      ≤ 2 * (Real.sqrt 2)⁻¹ * (2 + 1 / 10 + 1 / 72 + 1 / 416) + (8 / 3) * ((Real.sqrt 2)⁻¹ * (1 / 4) ^ 4) / (17 / 2) := by
  have hL := Real.log_pos one_lt_two
  have hH : IntegrableOn levyHead (Set.Ioi (Real.log 2)) :=
    integrable_finsetSum _ fun n _ => integrableOn_exp_Ioi_vendored _ 2 (by positivity)
  have hT := integrableOn_exp_Ioi_vendored (2 * (4:ℝ) + 1 / 2) (8 / 3) (by norm_num)
  have hmono : ∫ u in Set.Ioi (Real.log 2), levyW u ≤ ∫ u in Set.Ioi (Real.log 2),
      (levyHead u + (8 / 3) * exp (-(2 * (4:ℝ) + 1 / 2) * u)) :=
    setIntegral_mono_on (integrableOn_levyW_Ioi hL) (hH.add hT) measurableSet_Ioi fun u hu =>
      levyW_le_head_vendored (le_of_lt hu)
  refine le_trans hmono (le_of_eq ?_)
  rw [integral_add hH hT, integral_levyHead_vendored, integral_const_mul, integral_exp_Ioi_log_two_vendored (by norm_num)]
  have := exp_mul_log_two_vendored 4
  push_cast at this
  rw [this]
  norm_num
  ring

end RH.DoorH3

#print axioms RH.DoorH3.levyW_ge_vendored
#print axioms RH.DoorH3.levyW_le_vendored
#print axioms RH.DoorH3.Cin_ge_vendored
#print axioms RH.DoorH3.levyCos_ge_vendored
#print axioms RH.DoorH3.poleCos_eq_vendored
#print axioms RH.DoorH3.integral_levyW_Ioi_ge_vendored
#print axioms RH.DoorH3.integral_levyW_Ioi_le_vendored
