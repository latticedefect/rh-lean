-- VENDORED from intake/raw/plans_2026-11-12/door_h3_level_two/EvenTrial.lean@18a87634 (whole file, sealed as it is; source sha256 b57c7f3f8cd67a4ea16291554c598e0b6a32f520e6cd35eee5c467ede143cc2d): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Builds on `Certificate` (this folder) and the sealed `archKernel_zero_lt_sharp`.
import Vendor.Whole.Nov12.Certificate
import Theorems.Thm_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_lt_sharp

/-!
# An even trial vector at level 2, and the bottom of the door's form

The even vector `v₀ = (−3/8, 1, −3/8)` on `{−1, 0, 1}` (`f = L^{−1/2}(1 − (3/4) cos(2πx/L))` on `[0, L]`) has
`v₀·Q_1 v₀ < (15267/312500) v₀·v₀` for `Q = qWeil 2` (`v0_energy`), so `lamStar 2 < 15267/312500` (`lamStar_two_lt`).
With the odd-sector bound `oddBound_two`: for every `ε > 0` there are even unit vectors with energy below `lamStar 2 + ε`
(`even_trial_two`, the energy half of the door's H3 at level 2), and every vector's odd part is bounded by its excess
energy (`odd_part_two`).

The upper bound is read in the `y`-domain: `Φ(y) = 2(1 − y/L) + (9/16)(1 − y/L) cos(2πy/L) + (39/(32π)) sin(2πy/L)`
(`phiV_v0`); `w(y) ≤ 1/y + 1/2` (`levyW_le`) against `Φ(0) − Φ ≥ 0`; the `1/y` integral is `2 + (9/16) Cin(2π) −
(39/(32π)) Si(2π)`, with Taylor bounds for `Si` and `Cin` (`Si_ge`, `Cin_le`) checked by `decide +kernel`; the pole integral
is `4J₁ + (9/8)J₃ + (39/(16π))J₂` with `J₁`, `J₂` in closed form and `J₃ ≤ J₁ − L/2`; `c_L` from the sealed `k(0) < −5.356`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.DoorH3

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Real Matrix

/-! ## `Si(z) = ∫₀^z sin s / s` and Taylor bounds -/

/-- `Si(z) = ∫₀^z sin s / s ds`. -/
def Si (z : ℝ) : ℝ := ∫ s in (0:ℝ)..z, sin s / s

lemma abs_sin_div_le (s : ℝ) : |sin s / s| ≤ 1 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rw [abs_div, div_le_one (abs_pos.mpr hs)]
  exact abs_sin_le_abs

lemma intervalIntegrable_si {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable (fun s => sin s / s) volume a b :=
  intervalIntegrable_of_bound (C := 1) (measurable_sin.div measurable_id) hab fun s _ => abs_sin_div_le s

/-- `Si(z₂) ≥ Si(z₁) − (z₂ − z₁)` for `z₁ ≤ z₂`. -/
lemma Si_lip {z₁ z₂ : ℝ} (h0 : 0 ≤ z₁) (h : z₁ ≤ z₂) : Si z₁ - (z₂ - z₁) ≤ Si z₂ := by
  unfold Si
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_si h0)
    (intervalIntegrable_si h)]
  have : -(z₂ - z₁) ≤ ∫ s in z₁..z₂, sin s / s := by
    have := intervalIntegral.integral_mono_on h (by simp : IntervalIntegrable (fun _ => (-1:ℝ)) volume z₁ z₂)
      (intervalIntegrable_si h) fun s _ => (abs_le.mp (abs_sin_div_le s)).1
    simp at this
    linarith
  linarith

/-- `∫₀ᴸ sin(ωy)/y dy = Si(ωL)` for `ω > 0`. -/
lemma integral_sin_div {L ω : ℝ} (hω : 0 < ω) : ∫ y in (0:ℝ)..L, sin (ω * y) / y = Si (ω * L) := by
  unfold Si
  have h := intervalIntegral.integral_comp_mul_left (fun s => sin s / s) (a := 0) (b := L) hω.ne'
  simp only [mul_zero] at h
  calc ∫ y in (0:ℝ)..L, sin (ω * y) / y = ∫ y in (0:ℝ)..L, ω * (sin (ω * y) / (ω * y)) := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        · field_simp
    _ = ω * (ω⁻¹ • ∫ s in (0:ℝ)..ω * L, sin s / s) := by rw [intervalIntegral.integral_const_mul, h]
    _ = ∫ s in (0:ℝ)..ω * L, sin s / s := by rw [smul_eq_mul]; field_simp

/-- The Taylor polynomial `Σ_{m<M} (−1)^m x^{2m+1}/(2m+1)!` of `sin`. -/
def sinT (M : ℕ) (x : ℝ) : ℝ := ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)

lemma sinT_eq_im (M : ℕ) (x : ℝ) :
    sinT M x = (∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im := by
  induction M with
  | zero => simp [sinT]
  | succ M ih =>
    have e : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_im, Complex.add_im, ← ih]
    have h1 : (((x : ℂ) * Complex.I) ^ (2 * M) / ((2 * M).factorial : ℂ)).im = 0 := by
      rw [pow_two_mul_I', ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_im]
    have h2 : (((x : ℂ) * Complex.I) ^ (2 * M + 1) / ((2 * M + 1).factorial : ℂ)).im
        = (-1 : ℝ) ^ M * x ^ (2 * M + 1) / ((2 * M + 1).factorial : ℝ) := by
      rw [pow_succ, pow_two_mul_I']
      have : ((((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) * ((x : ℂ) * Complex.I) / (((2 * M + 1).factorial : ℕ) : ℂ))
          = ((((-1 : ℝ) ^ M * x ^ (2 * M) * x / ((2 * M + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re, pow_succ]
      ring
    rw [h1, h2]
    simp only [sinT, Finset.sum_range_succ]
    ring

/-- Taylor remainder for sine: `|sin x − sinT M x| ≤ 2|x|^{2M}/(2M)!` for `|x| ≤ M`. -/
lemma sinT_bound (M : ℕ) (x : ℝ) (hx : |x| ≤ M) :
    |sin x - sinT M x| ≤ 2 * (|x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * M) (by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith)
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
  have h1 : sin x - sinT M x
      = ((Complex.exp ((x : ℂ) * Complex.I)) - ∑ m ∈ Finset.range (2 * M),
          ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im := by
    rw [sinT_eq_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im]
  rw [h1]
  refine (Complex.abs_im_le_norm _).trans (hb.trans (le_of_eq ?_))
  ring

/-- The integrated Taylor lower bound for `Si`:
`siLow M z = Σ_{m<M} (−1)^m z^{2m+1}/((2m+1)(2m+1)!) − 2 z^{2M}/(2M (2M)!)`. -/
def siLow (M : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * z ^ (2 * m + 1) / ((2 * m + 1) * ((2 * m + 1).factorial : ℝ))
    - 2 * z ^ (2 * M) / (2 * M * ((2 * M).factorial : ℝ))

def siPoly (M : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * s ^ (2 * m) / ((2 * m + 1).factorial : ℝ)
    - 2 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ)

lemma siPoly_le {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs0 : 0 < s) (hsM : s ≤ M) : siPoly M s ≤ sin s / s := by
  have hb := sinT_bound M s (by rw [abs_of_pos hs0]; exact hsM)
  rw [abs_of_pos hs0] at hb
  have hle : sinT M s - 2 * (s ^ (2 * M) / ((2 * M).factorial : ℝ)) ≤ sin s := by linarith [(abs_le.mp hb).1]
  rw [le_div_iff₀ hs0]
  refine le_trans (le_of_eq ?_) hle
  rw [siPoly, sub_mul, Finset.sum_mul, sinT]
  have hpow : s ^ (2 * M - 1) * s = s ^ (2 * M) := by rw [← pow_succ]; congr 1; omega
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ]; ring
  · rw [show 2 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ) * s = 2 * (s ^ (2 * M - 1) * s) / ((2 * M).factorial : ℝ)
      by ring, hpow]
    ring

lemma integral_siPoly {M : ℕ} (hM : 1 ≤ M) (z : ℝ) : ∫ s in (0:ℝ)..z, siPoly M s = siLow M z := by
  unfold siPoly siLow
  have hc : ∀ m : ℕ, IntervalIntegrable (fun s : ℝ => (-1 : ℝ) ^ m * s ^ (2 * m) / ((2 * m + 1).factorial : ℝ))
      volume 0 z := fun m =>
    (by fun_prop : Continuous fun s : ℝ => (-1 : ℝ) ^ m * s ^ (2 * m) / ((2 * m + 1).factorial : ℝ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (intervalIntegrable_fun_sum _ fun m _ => hc m)
    ((by fun_prop : Continuous fun s : ℝ => 2 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_finsetSum fun m _ => hc m]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    push_cast
    have hf : (0:ℝ) < ((2 * m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    have h1 : 2 * M - 1 + 1 = 2 * M := by omega
    rw [h1, zero_pow (by omega), sub_zero]
    have h2 : ((2 * M - 1 : ℕ) : ℝ) + 1 = 2 * M := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2]
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    have hf : (0:ℝ) < ((2 * M).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp

/-- **Taylor lower bound for `Si`.** For `1 ≤ M` and `0 ≤ z ≤ M`, `siLow M z ≤ Si z`. -/
lemma Si_ge {M : ℕ} (hM : 1 ≤ M) {z : ℝ} (hz0 : 0 ≤ z) (hzM : z ≤ M) : siLow M z ≤ Si z := by
  rw [← integral_siPoly hM z]
  unfold Si
  refine intervalIntegral.integral_mono_ae_restrict hz0
    ((by unfold siPoly; fun_prop : Continuous (siPoly M)).intervalIntegrable _ _) (intervalIntegrable_si hz0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ))] with s hs hs0
  exact siPoly_le hM (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (hs.2.trans hzM)

/-- The integrated Taylor upper bound for `Cin`. -/
def cinHigh (M : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M - 1), (-1 : ℝ) ^ m * z ^ (2 * m + 2) / ((2 * m + 2) * ((2 * m + 2).factorial : ℝ))
    + 2 * z ^ (2 * M) / (2 * M * ((2 * M).factorial : ℝ))

def cinPolyHi (M : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M - 1), (-1 : ℝ) ^ m * s ^ (2 * m + 1) / ((2 * m + 2).factorial : ℝ)
    + 2 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ)

lemma cinPolyHi_ge {M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    (1 - cos s) / s ≤ cinPolyHi M s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs
  · simp only [cinPolyHi, div_zero]
    have h2 : 2 * M - 1 ≠ 0 := by omega
    simp only [zero_pow h2, mul_zero, zero_div, add_zero]
    refine Finset.sum_nonneg fun m _ => ?_
    simp
  have hb := cosT_bound M s (by rw [abs_of_nonneg hs0]; exact hsM)
  rw [abs_of_nonneg hs0] at hb
  have hle : 1 - cos s ≤ 1 - cosT M s + 2 * (s ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
    linarith [(abs_le.mp hb).1]
  rw [div_le_iff₀ hs]
  refine le_trans hle (le_of_eq ?_)
  rw [cosT_succ_split M s hM, cinPolyHi, add_mul, Finset.sum_mul]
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

lemma integral_cinPolyHi {M : ℕ} (hM : 1 ≤ M) (z : ℝ) : ∫ s in (0:ℝ)..z, cinPolyHi M s = cinHigh M z := by
  have h1 : ∀ s, cinPolyHi M s = cinPoly M s + 4 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ) := by
    intro s; unfold cinPolyHi cinPoly; ring
  have h2 : cinHigh M z = cinLow M z + 4 * z ^ (2 * M) / (2 * M * ((2 * M).factorial : ℝ)) := by
    unfold cinHigh cinLow; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_add ((by unfold cinPoly; fun_prop : Continuous (cinPoly M)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => 4 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ)).intervalIntegrable _ _),
    integral_cinPoly hM, h2]
  congr 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
  have h3 : 2 * M - 1 + 1 = 2 * M := by omega
  rw [h3, zero_pow (by omega), sub_zero]
  have h4 : ((2 * M - 1 : ℕ) : ℝ) + 1 = 2 * M := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h4]
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hf : (0:ℝ) < ((2 * M).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- **Taylor upper bound for `Cin`.** For `1 ≤ M` and `0 ≤ z ≤ M`, `Cin z ≤ cinHigh M z`. -/
lemma Cin_le {M : ℕ} (hM : 1 ≤ M) {z : ℝ} (hz0 : 0 ≤ z) (hzM : z ≤ M) : Cin z ≤ cinHigh M z := by
  rw [← integral_cinPolyHi hM z]
  unfold Cin
  refine intervalIntegral.integral_mono_on hz0 (intervalIntegrable_cin hz0 le_rfl)
    ((by unfold cinPolyHi; fun_prop : Continuous (cinPolyHi M)).intervalIntegrable _ _)
    fun s hs => cinPolyHi_ge hM hs.1 (hs.2.trans hzM)

/-- `siLow` over `ℚ`. -/
def siLowQ (M : ℕ) (z : ℚ) : ℚ :=
  ∑ m ∈ Finset.range M, (-1 : ℚ) ^ m * z ^ (2 * m + 1) / ((2 * m + 1) * ((2 * m + 1).factorial : ℚ))
    - 2 * z ^ (2 * M) / (2 * M * ((2 * M).factorial : ℚ))

/-- `cinHigh` over `ℚ`. -/
def cinHighQ (M : ℕ) (z : ℚ) : ℚ :=
  ∑ m ∈ Finset.range (M - 1), (-1 : ℚ) ^ m * z ^ (2 * m + 2) / ((2 * m + 2) * ((2 * m + 2).factorial : ℚ))
    + 2 * z ^ (2 * M) / (2 * M * ((2 * M).factorial : ℚ))

theorem si_cin_check : (1418149 / 1000000 : ℚ) ≤ siLowQ 16 (2 * (3141592 / 1000000)) ∧
    cinHighQ 16 (2 * (3141593 / 1000000)) ≤ 2437654 / 1000000 := by
  decide +kernel

/-- `Si(2π) ≥ 1.418147`. -/
lemma Si_two_pi : (1418147 / 1000000 : ℝ) ≤ Si (2 * π) := by
  have h := si_cin_check.1
  have h' : ((1418149 / 1000000 : ℚ) : ℝ) ≤ ((siLowQ 16 (2 * (3141592 / 1000000)) : ℚ) : ℝ) := by exact_mod_cast h
  have hc : ((siLowQ 16 (2 * (3141592 / 1000000)) : ℚ) : ℝ) = siLow 16 (2 * (3141592 / 1000000)) := by
    unfold siLowQ siLow; push_cast; rfl
  rw [hc] at h'
  push_cast at h'
  have h1 := Si_ge (M := 16) (by norm_num) (z := 2 * (3141592 / 1000000)) (by norm_num) (by norm_num)
  have hp := pi_gt'
  have hp1 := pi_lt'
  have h2 := Si_lip (z₁ := 2 * (3141592 / 1000000)) (z₂ := 2 * π) (by norm_num) (by linarith)
  linarith

/-- `Cin(2π) ≤ 2.437654`. -/
lemma Cin_two_pi : Cin (2 * π) ≤ 2437654 / 1000000 := by
  have h := si_cin_check.2
  have h' : ((cinHighQ 16 (2 * (3141593 / 1000000)) : ℚ) : ℝ) ≤ ((2437654 / 1000000 : ℚ) : ℝ) := by exact_mod_cast h
  have hc : ((cinHighQ 16 (2 * (3141593 / 1000000)) : ℚ) : ℝ) = cinHigh 16 (2 * (3141593 / 1000000)) := by
    unfold cinHighQ cinHigh; push_cast; rfl
  rw [hc] at h'
  push_cast at h'
  have h1 := Cin_le (M := 16) (by norm_num) (z := 2 * (3141593 / 1000000)) (by norm_num) (by norm_num)
  have hp := pi_lt'
  have h2 := Cin_mono (z₁ := 2 * π) (z₂ := 2 * (3141593 / 1000000)) (by positivity) (by linarith)
  linarith

/-! ## The trial vector -/

/-- `v₀ = (−3/8, 1, −3/8)` on `{−1, 0, 1}`. -/
def v0 : Idx 1 → ℝ := fun i => if i.1 = 0 then 1 else -3 / 8

lemma v0_even : ∀ i, v0 i.neg = v0 i := by
  intro i
  simp only [v0, Idx.neg, neg_eq_zero]

lemma v0_dot : v0 ⬝ᵥ v0 = 41 / 32 := by
  have : ∑ i : Idx 1, v0 i * v0 i = ∑ i ∈ Finset.Icc (-((1:ℕ):ℤ)) ((1:ℕ):ℤ),
      (if i = 0 then (1:ℝ) else -3 / 8) * (if i = 0 then (1:ℝ) else -3 / 8) :=
    Finset.sum_coe_sort (Finset.Icc (-((1:ℕ):ℤ)) ((1:ℕ):ℤ))
      (fun i => (if i = 0 then (1:ℝ) else -3 / 8) * (if i = 0 then (1:ℝ) else -3 / 8))
  rw [dotProduct, this]
  have hI : Finset.Icc (-((1:ℕ):ℤ)) ((1:ℕ):ℤ) = {-1, 0, 1} := by decide
  rw [hI]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

lemma psiDirac_int {L y : ℝ} (hL : 0 < L) (n : ℤ) : psiDirac L y n = -(1 / π) * sin (2 * π * n * y / L) := by
  unfold psiDirac
  have : 2 * π * (n : ℝ) * (1 - y / L) = n * (2 * π) - 2 * π * n * y / L := by field_simp
  rw [this, Real.sin_int_mul_two_pi_sub]; ring

lemma kC_diag' {L y : ℝ} (hL : 0 < L) (n : ℤ) : kC L y n n = 2 * (1 - y / L) * cos (2 * π * n * y / L) := by
  unfold kC
  rw [if_pos rfl]
  have : 2 * π * (n : ℝ) * (1 - y / L) = n * (2 * π) - 2 * π * n * y / L := by field_simp
  rw [this, Real.cos_int_mul_two_pi_sub]

lemma kC_off' {L y : ℝ} (hL : 0 < L) {m n : ℤ} (h : m ≠ n) :
    kC L y m n = (sin (2 * π * n * y / L) - sin (2 * π * m * y / L)) / (π * ((m : ℝ) - n)) := by
  unfold kC
  rw [if_neg h, psiDirac_int hL, psiDirac_int hL]
  have hπ := Real.pi_pos
  have hmn : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  field_simp
  ring

lemma sum_idx1 (F : Idx 1 → ℝ) :
    ∑ i, F i = F ⟨-1, by decide⟩ + F ⟨0, by decide⟩ + F ⟨1, by decide⟩ := by
  have hU : (Finset.univ : Finset (Idx 1)) = {⟨-1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **`Φ` of the trial vector.** For `0 ≤ y ≤ L`,
`Φ(y) = 2(1 − y/L) + (9/16)(1 − y/L) cos(2πy/L) + (39/(32π)) sin(2πy/L)`. -/
lemma phiV_v0 {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    phiV L v0 y = 2 * (1 - y / L) + 9 / 16 * ((1 - y / L) * cos (2 * π * y / L))
      + 39 / (32 * π) * sin (2 * π * y / L) := by
  unfold phiV
  simp only [qPt_re_kC hL hy0 hyL]
  rw [sum_idx1]
  simp only [sum_idx1, v0]
  norm_num
  have hπ := Real.pi_pos
  rw [kC_diag' hL (-1), kC_diag' hL 0, kC_diag' hL 1,
    kC_off' hL (show (-1:ℤ) ≠ 0 by decide), kC_off' hL (show (-1:ℤ) ≠ 1 by decide),
    kC_off' hL (show (0:ℤ) ≠ -1 by decide), kC_off' hL (show (0:ℤ) ≠ 1 by decide),
    kC_off' hL (show (1:ℤ) ≠ -1 by decide), kC_off' hL (show (1:ℤ) ≠ 0 by decide)]
  push_cast
  have e1 : 2 * π * (-1) * y / L = -(2 * π * y / L) := by ring
  have e2 : 2 * π * 1 * y / L = 2 * π * y / L := by ring
  have e3 : 2 * π * 0 * y / L = 0 := by ring
  rw [e1, e2, e3, Real.sin_neg, Real.cos_neg, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

/-! ## Elementary integrals on `[0, L]` -/

section Integrals

variable {L : ℝ}

lemma int_one_sub (hL : 0 < L) : ∫ y in (0:ℝ)..L, (1 - y / L) = L / 2 := by
  have hd : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt (fun y => y - y ^ 2 / (2 * L)) (1 - y / L) y := by
    intro y _
    have := (hasDerivAt_id' (x := y)).sub ((hasDerivAt_pow 2 y).div_const (2 * L))
    refine this.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun y : ℝ =>
    1 - y / L).intervalIntegrable _ _)]
  field_simp
  ring

lemma int_sin_two (hL : 0 < L) : ∫ y in (0:ℝ)..L, sin (2 * π * y / L) = 0 := by
  have h := integral_sin_int hL 2 (by norm_num)
  have e : ∀ y : ℝ, sin (π * ((2:ℤ):ℝ) * y / L) = sin (2 * π * y / L) := fun y => by push_cast; ring_nf
  simp_rw [e] at h
  rw [h]; norm_num

lemma int_cos_two (hL : 0 < L) : ∫ y in (0:ℝ)..L, cos (2 * π * y / L) = 0 := by
  have h := integral_cos_int hL 2
  have e : ∀ y : ℝ, cos (π * ((2:ℤ):ℝ) * y / L) = cos (2 * π * y / L) := fun y => by push_cast; ring_nf
  simp_rw [e] at h
  rw [h]; norm_num

lemma hasDerivAt_lin (y : ℝ) (ω : ℝ) : HasDerivAt (fun y : ℝ => ω * y) ω y := by
  simpa using (hasDerivAt_id y).const_mul ω

lemma int_lin_cos (hL : 0 < L) : ∫ y in (0:ℝ)..L, (1 - y / L) * cos (2 * π * y / L) = 0 := by
  set ω := 2 * π / L with hω
  have hω0 : ω ≠ 0 := by rw [hω]; positivity
  have hLne := hL.ne'
  have e : ∀ y, 2 * π * y / L = ω * y := fun y => by rw [hω]; ring
  simp_rw [e]
  have hd : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt (fun y => (1 - y / L) * sin (ω * y) / ω - cos (ω * y) / (L * ω ^ 2))
      ((1 - y / L) * cos (ω * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => 1 - y / L) (0 - 1 / L) y :=
      (hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id' (x := y)).div_const L)
    have := (((h1.mul (hasDerivAt_lin y ω).sin).div_const ω).sub ((hasDerivAt_lin y ω).cos.div_const (L * ω ^ 2)))
    refine this.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun y : ℝ =>
    (1 - y / L) * cos (ω * y)).intervalIntegrable _ _)]
  have hωL : ω * L = 2 * π := by rw [hω]; field_simp
  simp only [hωL, mul_zero, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  ring

lemma cosh_half_log_two : cosh (Real.log 2 / 2) = 3 / 4 * √2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (Real.log 2 / 2) = √2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have h2 : Real.exp (-(Real.log 2 / 2)) = (√2)⁻¹ := by rw [Real.exp_neg, h1]
  rw [h1, h2]
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  field_simp
  linarith

lemma int_cosh_lin (hL : 0 < L) :
    ∫ y in (0:ℝ)..L, cosh (y / 2) * (1 - y / L) = 4 / L * (cosh (L / 2) - 1) := by
  have hLne := hL.ne'
  have hd : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt (fun y => 2 * sinh (y / 2) * (1 - y / L) + 4 / L * cosh (y / 2))
      (cosh (y / 2) * (1 - y / L)) y := by
    intro y _
    have hy2 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) y := by simpa using (hasDerivAt_id y).div_const 2
    have h1 : HasDerivAt (fun y : ℝ => 1 - y / L) (0 - 1 / L) y :=
      (hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id' (x := y)).div_const L)
    have := ((hy2.sinh.const_mul 2).mul h1).add (hy2.cosh.const_mul (4 / L))
    refine this.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun y : ℝ =>
    cosh (y / 2) * (1 - y / L)).intervalIntegrable _ _)]
  simp [div_self hLne]
  ring

lemma int_cosh_sin (hL : 0 < L) :
    ∫ y in (0:ℝ)..L, cosh (y / 2) * sin (2 * π * y / L)
      = 2 * (2 * π / L) * (1 - cosh (L / 2)) / (1 / 2 + 2 * (2 * π / L) ^ 2) := by
  set ω := 2 * π / L with hω
  have hLne := hL.ne'
  have hd0 : 0 < 1 / 2 + 2 * ω ^ 2 := by positivity
  have e : ∀ y, 2 * π * y / L = ω * y := fun y => by rw [hω]; ring
  simp_rw [e]
  have hd : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt
      (fun y => (sinh (y / 2) * sin (ω * y) - 2 * ω * cosh (y / 2) * cos (ω * y)) / (1 / 2 + 2 * ω ^ 2))
      (cosh (y / 2) * sin (ω * y)) y := by
    intro y _
    have hy2 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) y := by simpa using (hasDerivAt_id y).div_const 2
    have := ((hy2.sinh.mul (hasDerivAt_lin y ω).sin).sub
      ((hy2.cosh.const_mul (2 * ω)).mul (hasDerivAt_lin y ω).cos)).div_const (1 / 2 + 2 * ω ^ 2)
    refine this.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun y : ℝ =>
    cosh (y / 2) * sin (ω * y)).intervalIntegrable _ _)]
  have hωL : ω * L = 2 * π := by rw [hω]; field_simp
  simp only [hωL, mul_zero, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, zero_div,
    Real.sinh_zero, Real.cosh_zero]
  field_simp
  ring

lemma int_cosh_lin_cos_le (hL : 0 < L) :
    ∫ y in (0:ℝ)..L, cosh (y / 2) * ((1 - y / L) * cos (2 * π * y / L)) ≤ 4 / L * (cosh (L / 2) - 1) - L / 2 := by
  have hc : ∀ y, cosh (y / 2) * ((1 - y / L) * cos (2 * π * y / L))
      = (1 - y / L) * cos (2 * π * y / L) + (cosh (y / 2) - 1) * (1 - y / L) * cos (2 * π * y / L) := by
    intro y; ring
  simp_rw [hc]
  have hi1 : IntervalIntegrable (fun y => (1 - y / L) * cos (2 * π * y / L)) volume 0 L :=
    (by fun_prop : Continuous fun y : ℝ => (1 - y / L) * cos (2 * π * y / L)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y => (cosh (y / 2) - 1) * (1 - y / L) * cos (2 * π * y / L)) volume 0 L :=
    (by fun_prop : Continuous fun y : ℝ => (cosh (y / 2) - 1) * (1 - y / L) * cos (2 * π * y / L)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, int_lin_cos hL, zero_add]
  have hmono : ∫ y in (0:ℝ)..L, (cosh (y / 2) - 1) * (1 - y / L) * cos (2 * π * y / L)
      ≤ ∫ y in (0:ℝ)..L, (cosh (y / 2) - 1) * (1 - y / L) := by
    refine intervalIntegral.integral_mono_on hL.le hi2 ((by fun_prop : Continuous fun y : ℝ =>
      (cosh (y / 2) - 1) * (1 - y / L)).intervalIntegrable _ _) fun y hy => ?_
    have h1 : 0 ≤ cosh (y / 2) - 1 := by linarith [Real.one_le_cosh (y / 2)]
    have h2 : 0 ≤ 1 - y / L := by rw [sub_nonneg, div_le_one hL]; exact hy.2
    have h3 := Real.cos_le_one (2 * π * y / L)
    nlinarith [mul_nonneg h1 h2]
  have he : ∫ y in (0:ℝ)..L, (cosh (y / 2) - 1) * (1 - y / L) = 4 / L * (cosh (L / 2) - 1) - L / 2 := by
    have : ∀ y, (cosh (y / 2) - 1) * (1 - y / L) = cosh (y / 2) * (1 - y / L) - (1 - y / L) := fun y => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun y : ℝ => cosh (y / 2) * (1 - y / L)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => 1 - y / L).intervalIntegrable _ _), int_cosh_lin hL, int_one_sub hL]
  linarith

end Integrals

/-! ## The energy of the trial vector -/

lemma ii_one_sub_cos_div {L ω : ℝ} (hL : 0 < L) (_hω : 0 < ω) :
    IntervalIntegrable (fun y => (1 - cos (ω * y)) / y) volume 0 L := by
  refine intervalIntegrable_of_bound (f := fun y => (1 - cos (ω * y)) / y) (C := ω ^ 2 * L / 2)
    ((measurable_const.sub (measurable_cos.comp (measurable_const_mul ω))).div measurable_id) hL.le
    fun y hy => ?_
  have hy0 : 0 < y := hy.1
  have h1 := one_sub_cos_nonneg (ω * y)
  have h2 : 1 - cos (ω * y) ≤ (ω * y) ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := ω * y)]
  rw [abs_of_nonneg (div_nonneg h1 hy0.le), div_le_iff₀ hy0]
  have : (ω * y) ^ 2 / 2 ≤ ω ^ 2 * L / 2 * y := by
    have := hy.2
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg ω) hy0.le)]
  linarith

lemma ii_sin_div {L ω : ℝ} (hL : 0 < L) (hω : 0 < ω) :
    IntervalIntegrable (fun y => sin (ω * y) / y) volume 0 L := by
  refine intervalIntegrable_of_bound (f := fun y => sin (ω * y) / y) (C := ω)
    ((measurable_sin.comp (measurable_const_mul ω)).div measurable_id) hL.le fun y hy => ?_
  have hy0 : 0 < y := hy.1
  have h := abs_sin_le_abs (x := ω * y)
  rw [abs_of_pos (mul_pos hω hy0)] at h
  rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
  exact h

lemma lamStar_le_rayleigh {x : ℝ} (hx : 1 < x) {N : ℕ} (v : Idx N → ℝ) (hv : 0 < v ⬝ᵥ v) :
    lamStar x ≤ (v ⬝ᵥ trunc (qWeil x) N *ᵥ v) / (v ⬝ᵥ v) := by
  set t := v ⬝ᵥ v with ht
  set c := (Real.sqrt t)⁻¹ with hc
  have hc2 : c * c = t⁻¹ := by rw [hc, ← mul_inv, Real.mul_self_sqrt hv.le]
  have hu : (c • v) ⬝ᵥ (c • v) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc2, ← ht, inv_mul_cancel₀ hv.ne']
  have hq : (c • v) ⬝ᵥ trunc (qWeil x) N *ᵥ (c • v) = (v ⬝ᵥ trunc (qWeil x) N *ᵥ v) / t := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc2,
      inv_mul_eq_div]
  exact csInf_le ⟨lamWeil x, rayleigh_lower hx⟩ ⟨N, c • v, hu, hq.symm⟩

/-- The Lévy part of the trial vector's energy: `∫₀ᴸ w (Φ(0) − Φ) ≤ 3.362546`. -/
lemma levy_part_v0 :
    ∫ y in (0:ℝ)..Real.log 2, levyW y * (phiV (Real.log 2) v0 0 - phiV (Real.log 2) v0 y) ≤ 1681273 / 500000 := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos one_lt_two
  have hL1 := log2_lt
  have hLone : L ≤ 1 := by linarith
  have hπ1 := pi_lt'
  have hπ := Real.pi_pos
  have hLne := hL.ne'
  set ω := 2 * π / L with hω
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hωy : ∀ y, 2 * π * y / L = ω * y := fun y => by rw [hω]; ring
  have hωL : ω * L = 2 * π := by rw [hω]; field_simp
  have hΦ : ∀ y ∈ Set.Icc 0 L, phiV L v0 y = 2 * (1 - y / L) + 9 / 16 * ((1 - y / L) * cos (ω * y))
      + 39 / (32 * π) * sin (ω * y) := fun y hy => by rw [phiV_v0 hL hy.1 hy.2, hωy]
  have hΦ0 : phiV L v0 0 = 41 / 16 := by rw [hΦ 0 ⟨le_rfl, hL.le⟩]; simp; norm_num
  set g1 : ℝ → ℝ := fun y => 2 / L + 9 / 16 * ((1 - cos (ω * y)) / y) + 9 / 16 * (cos (ω * y) / L)
    - 39 / (32 * π) * (sin (ω * y) / y) with hg1
  set g2 : ℝ → ℝ := fun y => 2 * (y / L) + 9 / 16 * (1 - (1 - y / L) * cos (ω * y)) - 39 / (32 * π) * sin (ω * y)
    with hg2
  have hdiff : ∀ y ∈ Set.Icc 0 L, phiV L v0 0 - phiV L v0 y = g2 y := fun y hy => by
    rw [hΦ0, hΦ y hy]; simp only [hg2]; ring
  have i1 := ii_one_sub_cos_div hL hω0
  have i2 := ii_sin_div hL hω0
  have icos : IntervalIntegrable (fun y => cos (ω * y) / L) volume 0 L :=
    (by fun_prop : Continuous fun y : ℝ => cos (ω * y) / L).intervalIntegrable _ _
  have hg1int : IntervalIntegrable g1 volume 0 L :=
    ((intervalIntegrable_const.add (i1.const_mul _)).add (icos.const_mul _)).sub (i2.const_mul _)
  have hg2int : IntervalIntegrable g2 volume 0 L := (by fun_prop : Continuous g2).intervalIntegrable _ _
  have hE : ∫ y in (0:ℝ)..L, levyW y * (phiV L v0 0 - phiV L v0 y)
      ≤ ∫ y in (0:ℝ)..L, (g1 y + 1 / 2 * g2 y) := by
    refine intervalIntegral.integral_mono_on hL.le (intervalIntegrable_levyW_phiV hL v0)
      (hg1int.add (hg2int.const_mul _)) fun y hy => ?_
    rcases eq_or_lt_of_le hy.1 with h0 | hy0
    · subst h0
      simp only [sub_self, mul_zero, hg1, hg2]
      simp
      positivity
    have hD : 0 ≤ phiV L v0 0 - phiV L v0 y := by
      have := abs_phiV_le hL hy.1 v0
      linarith [le_abs_self (phiV L v0 y)]
    have hw := levyW_le hy0 (hy.2.trans hLone)
    have h1 : levyW y * (phiV L v0 0 - phiV L v0 y) ≤ (1 / y + 1 / 2) * (phiV L v0 0 - phiV L v0 y) :=
      mul_le_mul_of_nonneg_right (by linarith) hD
    refine h1.trans (le_of_eq ?_)
    rw [hdiff y hy]
    simp only [hg1, hg2]
    field_simp
    ring
  have hint_g1 : ∫ y in (0:ℝ)..L, g1 y = 2 + 9 / 16 * Cin (2 * π) - 39 / (32 * π) * Si (2 * π) := by
    simp only [hg1]
    rw [intervalIntegral.integral_sub ((intervalIntegrable_const.add (i1.const_mul _)).add (icos.const_mul _))
      (i2.const_mul _), intervalIntegral.integral_add (intervalIntegrable_const.add (i1.const_mul _))
      (icos.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, intervalIntegral.integral_div]
    rw [integral_one_sub_cos_div hω0, integral_sin_div hω0, hωL]
    have hc : ∫ y in (0:ℝ)..L, cos (ω * y) = 0 := by
      have := int_cos_two hL; simp_rw [hωy] at this; exact this
    rw [hc]
    simp only [sub_zero, smul_eq_mul, zero_div, mul_zero, add_zero]
    field_simp
  have hint_g2 : ∫ y in (0:ℝ)..L, g2 y = 25 / 16 * L := by
    have hs : ∫ y in (0:ℝ)..L, sin (ω * y) = 0 := by
      have := int_sin_two hL; simp_rw [hωy] at this; exact this
    have hlc : ∫ y in (0:ℝ)..L, (1 - y / L) * cos (ω * y) = 0 := by
      have := int_lin_cos hL; simp_rw [hωy] at this; exact this
    have hyL : ∫ y in (0:ℝ)..L, y / L = L / 2 := by
      rw [intervalIntegral.integral_div, integral_id, zero_pow two_ne_zero, sub_zero]
      field_simp
    simp only [hg2]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun y : ℝ => 2 * (y / L) + 9 / 16 *
      (1 - (1 - y / L) * cos (ω * y))).intervalIntegrable _ _) ((by fun_prop : Continuous fun y : ℝ =>
      39 / (32 * π) * sin (ω * y)).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous fun y : ℝ => 2 * (y / L)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ => 9 / 16 * (1 - (1 - y / L) * cos (ω * y))).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous fun y : ℝ =>
      (1 - y / L) * cos (ω * y)).intervalIntegrable _ _), hlc, hs, hyL]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, mul_zero]
    ring
  rw [intervalIntegral.integral_add hg1int (hg2int.const_mul _), intervalIntegral.integral_const_mul,
    hint_g1, hint_g2] at hE
  have hSi := Si_two_pi
  have hCin := Cin_two_pi
  have hSi_term : 39 / (32 * (3141593 / 1000000)) * (1418147 / 1000000) ≤ 39 / (32 * π) * Si (2 * π) :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) hSi
      (by norm_num) (by positivity)
  linarith

/-- The pole part of the trial vector's energy: `∫₀ᴸ 2cosh(y/2) Φ ≤ 1.398969`. -/
lemma pole_part_v0 :
    ∫ y in (0:ℝ)..Real.log 2, 2 * cosh (y / 2) * phiV (Real.log 2) v0 y ≤ 1398969 / 1000000 := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos one_lt_two
  have hL0 := log2_gt
  have hL1 := log2_lt
  have hπ0 := pi_gt'
  have hπ1 := pi_lt'
  have hπ := Real.pi_pos
  have hLne := hL.ne'
  have hc : ∫ y in (0:ℝ)..L, 2 * cosh (y / 2) * phiV L v0 y
      = ∫ y in (0:ℝ)..L, (4 * (cosh (y / 2) * (1 - y / L))
        + 9 / 8 * (cosh (y / 2) * ((1 - y / L) * cos (2 * π * y / L)))
        + 39 / (16 * π) * (cosh (y / 2) * sin (2 * π * y / L))) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL.le] at hy
    show 2 * cosh (y / 2) * phiV L v0 y = _
    rw [phiV_v0 hL hy.1 hy.2]
    field_simp
    ring
  rw [hc, intervalIntegral.integral_add ((by fun_prop : Continuous fun y : ℝ => 4 * (cosh (y / 2) * (1 - y / L))
    + 9 / 8 * (cosh (y / 2) * ((1 - y / L) * cos (2 * π * y / L)))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y : ℝ => 39 / (16 * π) * (cosh (y / 2) * sin (2 * π * y / L))).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous fun y : ℝ => 4 * (cosh (y / 2) * (1 - y / L))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => 9 / 8 * (cosh (y / 2) * ((1 - y / L) * cos (2 * π * y / L)))).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  have hJ3 := int_cosh_lin_cos_le hL
  rw [int_cosh_lin hL, int_cosh_sin hL]
  have hch : cosh (L / 2) = 3 / 4 * √2 := cosh_half_log_two
  have hs0 := sqrt2_gt
  have hs1 := sqrt2_lt
  have hsq : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hJ1b : 4 / L * (cosh (L / 2) - 1) ≤ (3 * (141421357 / 100000000) - 4) / (6931471803 / 10000000000) := by
    rw [hch, show 4 / L * (3 / 4 * √2 - 1) = (3 * √2 - 4) / L by field_simp]
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) hL0.le
  have hJ2b : 39 / (16 * π) * (2 * (2 * π / L) * (1 - cosh (L / 2)) / (1 / 2 + 2 * (2 * π / L) ^ 2))
      ≤ -(39 / 4) * ((3 / 4 * (141421356 / 100000000) - 1) * (6931471803 / 10000000000)
        / ((6931471808 / 10000000000) ^ 2 / 2 + 8 * (3141593 / 1000000) ^ 2)) := by
    have e : 39 / (16 * π) * (2 * (2 * π / L) * (1 - cosh (L / 2)) / (1 / 2 + 2 * (2 * π / L) ^ 2))
        = -(39 / 4) * ((3 / 4 * √2 - 1) * L / (L ^ 2 / 2 + 8 * π ^ 2)) := by
      rw [hch]; field_simp; ring
    rw [e, neg_mul, neg_mul, neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div₀ (mul_nonneg (by linarith) hL.le) _ (by positivity) _
    · exact mul_le_mul (by linarith) hL0.le (by norm_num) (by linarith)
    · nlinarith
  norm_num at hJ1b hJ2b ⊢
  linarith

/-- `c_L ≤ −1.181121` at `L = log 2`. -/
lemma cArch_le_two : cArch (Real.log 2) ≤ -1181121 / 1000000 := by
  unfold cArch
  have h1 := RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_lt_sharp
  have h2 := integral_levyW_Ioi_le
  have h3 : (√2)⁻¹ ≤ (100000000 / 141421356 : ℝ) := by
    rw [show (100000000 / 141421356 : ℝ) = (141421356 / 100000000)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) sqrt2_gt.le
  norm_num at h1 h2 ⊢
  nlinarith

/-- **The energy of the trial vector.** `v₀·Q_1 v₀ < (15267/312500) · v₀·v₀` for `Q = qWeil 2`. On the path: the bottom
of the door's form at level 2 lies below the odd sector's bound. -/
theorem v0_energy : v0 ⬝ᵥ trunc (qWeil 2) 1 *ᵥ v0 < (15267 / 312500) * (v0 ⬝ᵥ v0) := by
  rw [form_two, v0_dot]
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΦ0 : phiV (Real.log 2) v0 0 = 41 / 16 := by rw [phiV_v0 hL le_rfl hL.le]; simp; norm_num
  have hA : archPair (Real.log 2) (phiV (Real.log 2) v0) = cArch (Real.log 2) * phiV (Real.log 2) v0 0 +
      (1 / 2) * ∫ y in (0:ℝ)..Real.log 2, levyW y * (phiV (Real.log 2) v0 0 - phiV (Real.log 2) v0 y) := by
    unfold archPair cArch; ring
  rw [hA, hΦ0]
  have h1 := levy_part_v0
  have h2 := pole_part_v0
  have h3 := cArch_le_two
  rw [hΦ0] at h1
  linarith

/-- **`lamStar 2 < 15267/312500`.** The bottom of the door's form at level 2 is below the odd sector's bound. -/
theorem lamStar_two_lt : lamStar 2 < 15267 / 312500 := by
  have hv : (0:ℝ) < v0 ⬝ᵥ v0 := by rw [v0_dot]; norm_num
  have h := lamStar_le_rayleigh one_lt_two v0 hv
  have h2 := v0_energy
  rw [le_div_iff₀ hv] at h
  have : lamStar 2 * (v0 ⬝ᵥ v0) < 15267 / 312500 * (v0 ⬝ᵥ v0) := lt_of_le_of_lt h h2
  exact lt_of_mul_lt_mul_right this hv.le

/-! ## The door's H3 at level 2 -/

/-- **The energy half of H3 at level 2.** For every `ε > 0` there is an even unit vector `u` (`u (−i) = u i`) on some
`{−N, …, N}` with `u·Q_N u < lamStar 2 + ε`, `Q = qWeil 2`. On the path: H3 of
`RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states` at the level `x = 2` asks for such vectors (also close to the
ground state); the bottom of the form is reached in the even sector. -/
theorem even_trial_two : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
    u ⬝ᵥ trunc (qWeil 2) N *ᵥ u < lamStar 2 + ε :=
  even_trial_of_oddBound one_lt_two oddBound_two lamStar_two_lt

/-- **Near-minimisers are nearly even at level 2.** Every `v` has
`(15267/312500 − lamStar 2) · o·o ≤ v·Q_N v − lamStar 2 · v·v` with `15267/312500 − lamStar 2 > 0`, `o` the odd part of `v`.
On the path: any trial vector within `ε` of `lamStar 2` has odd part of mass at most `ε/(0.0488 − lamStar 2)`. -/
theorem odd_part_two : 0 < 15267 / 312500 - lamStar 2 ∧ ∀ (N : ℕ) (v : Idx N → ℝ),
    (15267 / 312500 - lamStar 2) * (oddPart v ⬝ᵥ oddPart v)
      ≤ v ⬝ᵥ trunc (qWeil 2) N *ᵥ v - lamStar 2 * (v ⬝ᵥ v) :=
  ⟨by linarith [lamStar_two_lt], odd_part_le one_lt_two oddBound_two⟩

end RH.DoorH3

#print axioms RH.DoorH3.v0_energy
#print axioms RH.DoorH3.lamStar_two_lt
#print axioms RH.DoorH3.even_trial_two
#print axioms RH.DoorH3.odd_part_two
