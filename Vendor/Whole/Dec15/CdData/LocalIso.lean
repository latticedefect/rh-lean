import Vendor.Whole.Dec15.CdData.LocalAniso

/-!
# Isotropy away from the ramified prime

Away from `q'` the reduced norm of each of the five algebras has a nonzero zero over `ℚ_p`:

* **a square root gives a zero** (`not_aniso_of_sq`, `not_aniso_of_int_sq`): `z² = a x₁² + b x₂² − ab x₃²` with `z ≠ 0`
  is the nonzero zero `(z, x₁, x₂, x₃)` of `x₀² − a x₁² − b x₂² + ab x₃²`;
* **Hensel at odd `p` and at `2`** (`exists_sq_of_odd`, `exists_sq_two`): an integer `r ≡ 1 mod p` (`p` odd), or
  `r ≡ 1 mod 8` (`p = 2`), is a square in `ℤ_p`;
* **odd `p` not dividing `ab`** (`not_aniso_odd`): over `𝔽_p` there are `s, t` with `a s² + b t² = 1`
  (`FiniteField.exists_root_sum_quadratic`), and Hensel lifts `√(a s² + b t²)`;
* **the remaining primes** (`not_aniso_two_one_three`, `not_aniso_two_one_seven`, `not_aniso_two_two_thirteen`,
  `not_aniso_two_three_five`, `not_aniso_three_three_five`): explicit square roots `√−7`, `√−15`, `√−23` in `ℚ_2` and
  `√−5` in `ℚ_3`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra Polynomial
open scoped Quaternion

namespace RH.CdData

section Zero

/-- **A square root gives a zero**: if `z² = a x₁² + b x₂² − ab x₃²` with `z ≠ 0`, the reduced norm of `ℍ[K, a, b]`
has a nonzero zero. -/
theorem not_aniso_of_sq {K : Type*} [Field K] (a b z x₁ x₂ x₃ : K)
    (hz : z ^ 2 = a * x₁ ^ 2 + b * x₂ ^ 2 - a * b * x₃ ^ 2) (hz0 : z ≠ 0) : ¬ Aniso K a b := by
  rw [aniso_iff_coords]
  intro h
  exact hz0 (h z x₁ x₂ x₃ (by rw [hz]; ring)).1

variable {p : ℕ} [Fact p.Prime]

/-- **An integer square root gives a zero over `ℚ_p`**: if `a x₁² + b x₂² − ab x₃²` (integers) is nonzero and a square
in `ℤ_p`, the reduced norm of `ℍ[ℚ_p, a, b]` has a nonzero zero. -/
theorem not_aniso_of_int_sq (a b x₁ x₂ x₃ : ℤ) (z : ℤ_[p])
    (hz : z ^ 2 = ((a * x₁ ^ 2 + b * x₂ ^ 2 - a * b * x₃ ^ 2 : ℤ) : ℤ_[p]))
    (h0 : a * x₁ ^ 2 + b * x₂ ^ 2 - a * b * x₃ ^ 2 ≠ 0) : ¬ Aniso ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
  have hzq : (z : ℚ_[p]) ^ 2 = ((a * x₁ ^ 2 + b * x₂ ^ 2 - a * b * x₃ ^ 2 : ℤ) : ℚ_[p]) := by
    rw [← PadicInt.coe_pow, hz, PadicInt.coe_intCast]
  have hr0 : ((a * x₁ ^ 2 + b * x₂ ^ 2 - a * b * x₃ ^ 2 : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast h0
  refine not_aniso_of_sq (a : ℚ_[p]) (b : ℚ_[p]) (z : ℚ_[p]) (x₁ : ℚ_[p]) (x₂ : ℚ_[p]) (x₃ : ℚ_[p]) ?_ ?_
  · rw [hzq]
    push_cast
    ring
  · intro h
    apply hr0
    rw [← hzq, h]
    ring

end Zero

section Hensel

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Hensel at odd `p`**: an integer `r ≡ 1 mod p` is a square in `ℤ_p`. -/
theorem exists_sq_of_odd (hp2 : p ≠ 2) (r : ℤ) (h : (p : ℤ) ∣ r - 1) : ∃ z : ℤ_[p], z ^ 2 = r := by
  apply exists_sq_eq_of_norm (r : ℤ_[p]) 1
  have h2 : ‖(2 : ℤ_[p]) * 1‖ = 1 := by
    rw [mul_one]
    have hc : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
    have := (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr hc
    exact_mod_cast this
  have e : (1 : ℤ_[p]) ^ 2 - (r : ℤ_[p]) = ((1 - r : ℤ) : ℤ_[p]) := by push_cast; ring
  rw [h2, e, one_pow, PadicInt.norm_int_lt_one_iff_dvd, show (1 : ℤ) - r = -(r - 1) by ring, dvd_neg]
  exact h

end Hensel

section HenselTwo

/-- **Hensel at `2`**: an integer `r ≡ 1 mod 8` is a square in `ℤ_2`. -/
theorem exists_sq_two (r : ℤ) (h : (8 : ℤ) ∣ r - 1) : ∃ z : ℤ_[2], z ^ 2 = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply exists_sq_eq_of_norm (r : ℤ_[2]) 1
  have h2 : ‖(2 : ℤ_[2]) * 1‖ = 2⁻¹ := by
    rw [mul_one]
    exact_mod_cast PadicInt.norm_p (p := 2)
  rw [h2]
  have e : (1 : ℤ_[2]) ^ 2 - (r : ℤ_[2]) = ((1 - r : ℤ) : ℤ_[2]) := by push_cast; ring
  rw [e]
  have h8 : ‖((1 - r : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := by
    rw [PadicInt.norm_int_le_pow_iff_dvd, show (1 : ℤ) - r = -(r - 1) by ring, dvd_neg]
    norm_num
    exact h
  calc ‖((1 - r : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) := h8
    _ < (2⁻¹ : ℝ) ^ 2 := by norm_num

end HenselTwo

section Odd

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Isotropy at odd `p` not dividing `ab`**: there are `s, t ∈ 𝔽_p` with `a s² + b t² = 1`, and Hensel lifts
`√(a s² + b t²)` to `ℤ_p`, so the reduced norm of `ℍ[ℚ_p, a, b]` has a nonzero zero. -/
theorem not_aniso_odd (hp2 : p ≠ 2) (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ Aniso ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
  have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hb' : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  have hf : degree (C (a : ZMod p) * X ^ 2) = 2 := by
    rw [degree_C_mul_X_pow 2 ha']
    rfl
  have hg : degree (C (b : ZMod p) * X ^ 2 + C (-1)) = 2 := by
    rw [degree_add_C, degree_C_mul_X_pow 2 hb']
    · rfl
    · rw [degree_C_mul_X_pow 2 hb']
      exact compareOfLessAndEq_eq_lt.mp rfl
  have hcard : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact (hp.out.eq_two_or_odd).resolve_left hp2
  obtain ⟨s, t, hst⟩ := FiniteField.exists_root_sum_quadratic hf hg hcard
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hst
  set r : ℤ := a * (s.val : ℤ) ^ 2 + b * (t.val : ℤ) ^ 2 - a * b * 0 ^ 2 with hr
  have hr1 : (p : ℤ) ∣ r - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hr]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination hst
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_sub, dvd_neg] at hr1
    exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by exact_mod_cast hr1)))
  obtain ⟨z, hz⟩ := exists_sq_of_odd hp2 r hr1
  exact not_aniso_of_int_sq a b (s.val : ℤ) (t.val : ℤ) 0 z hz hr0

end Odd

section Explicit

/-- `ℍ[ℚ, −1, −3]` splits at `2`: `(√−7)² = −1·2² − 3·1²`. -/
theorem not_aniso_two_one_three : ¬ Aniso ℚ_[2] ((-1 : ℤ) : ℚ_[2]) ((-3 : ℤ) : ℚ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_sq_two (-1 * 2 ^ 2 + -3 * 1 ^ 2 - -1 * -3 * 0 ^ 2) (by norm_num)
  exact not_aniso_of_int_sq (-1) (-3) 2 1 0 z hz (by norm_num)

/-- `ℍ[ℚ, −1, −7]` splits at `2`: `(√−7)² = −7·1²`. -/
theorem not_aniso_two_one_seven : ¬ Aniso ℚ_[2] ((-1 : ℤ) : ℚ_[2]) ((-7 : ℤ) : ℚ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_sq_two (-1 * 0 ^ 2 + -7 * 1 ^ 2 - -1 * -7 * 0 ^ 2) (by norm_num)
  exact not_aniso_of_int_sq (-1) (-7) 0 1 0 z hz (by norm_num)

/-- `ℍ[ℚ, −2, −13]` splits at `2`: `(√−15)² = −2·1² − 13·1²`. -/
theorem not_aniso_two_two_thirteen : ¬ Aniso ℚ_[2] ((-2 : ℤ) : ℚ_[2]) ((-13 : ℤ) : ℚ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_sq_two (-2 * 1 ^ 2 + -13 * 1 ^ 2 - -2 * -13 * 0 ^ 2) (by norm_num)
  exact not_aniso_of_int_sq (-2) (-13) 1 1 0 z hz (by norm_num)

/-- `ℍ[ℚ, −3, −5]` splits at `2`: `(√−23)² = −3·1² − 5·1² − 15·1²`. -/
theorem not_aniso_two_three_five : ¬ Aniso ℚ_[2] ((-3 : ℤ) : ℚ_[2]) ((-5 : ℤ) : ℚ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_sq_two (-3 * 1 ^ 2 + -5 * 1 ^ 2 - -3 * -5 * 1 ^ 2) (by norm_num)
  exact not_aniso_of_int_sq (-3) (-5) 1 1 1 z hz (by norm_num)

/-- `ℍ[ℚ, −3, −5]` splits at `3`: `(√−5)² = −5·1²`. -/
theorem not_aniso_three_three_five : ¬ Aniso ℚ_[3] ((-3 : ℤ) : ℚ_[3]) ((-5 : ℤ) : ℚ_[3]) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz⟩ := exists_sq_of_odd (p := 3) (by norm_num) (-3 * 0 ^ 2 + -5 * 1 ^ 2 - -3 * -5 * 0 ^ 2)
    (by norm_num)
  exact not_aniso_of_int_sq (-3) (-5) 0 1 0 z hz (by norm_num)

end Explicit

end RH.CdData
