import Vendor.Whole.Dec15.CdData.LocalIso

/-!
# The five class-number-one algebras are ramified exactly at `q'` and `∞`

`IsDefiniteRamifiedExactlyAt a b q` is the `hdef` hypothesis of the Cerednik–Drinfeld chain (`CdGamma`, `CdSSGenus`,
`OggFrobCD`, `OggRings`). This file proves it for the five algebras of the class-number-one orders:

* **the door** (`isDefiniteRamifiedExactlyAt_of_aniso_iff`): for integers `a, b < 0` and a prime `q`, the hypothesis
  holds once `ℍ[ℚ_P, a, b]` is anisotropic exactly at `P = q`, for every prime `P`;
* **anisotropic exactly at `q'`** (`aniso_iff_eq_two`, …, `aniso_iff_eq_thirteen`): `aniso_two` and
  `aniso_of_nonresidue` at `q'`; `not_aniso_odd` at odd `P ∤ ab`; the explicit square roots at the remaining `P`;
* **the five** (`isDefiniteRamifiedExactlyAt_two`, …, `_thirteen`): `(−1, −1)` at `2`, `(−1, −3)` at `3`, `(−3, −5)` at
  `5`, `(−1, −7)` at `7`, `(−2, −13)` at `13`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Quaternion

namespace RH.CdData

section Door

/-- **The door**: for integers `a, b < 0` and a prime `q`, if `ℍ[ℚ_P, a, b]` is anisotropic exactly when `P = q`, for
every prime `P`, then `ℍ[ℚ, a, b]` is definite and ramified exactly at `q` (and `∞`). -/
theorem isDefiniteRamifiedExactlyAt_of_aniso_iff (a b : ℤ) (q : ℕ) (hq : q.Prime) (ha : a < 0) (hb : b < 0)
    (h : ∀ (P : ℕ) [Fact P.Prime], Aniso ℚ_[P] (a : ℚ_[P]) (b : ℚ_[P]) ↔ P = q) :
    IsDefiniteRamifiedExactlyAt (a : ℚ) (b : ℚ) q := by
  rw [isDefiniteRamifiedExactlyAt_iff]
  refine ⟨by exact_mod_cast ha, by exact_mod_cast hb, fun v => ?_⟩
  rw [mem_asIdeal_iff v q hq]
  have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
  refine (aniso_adicCompletion_iff v a b).trans ?_
  rw [Rat.cast_intCast, Rat.cast_intCast]
  exact h _

end Door

section Primes

variable {P : ℕ} [hP : Fact P.Prime]

theorem not_dvd_neg_of_ne (q : ℕ) (hq : q.Prime) (h : P ≠ q) : ¬ (P : ℤ) ∣ -(q : ℤ) := by
  rw [dvd_neg, Int.natCast_dvd_natCast]
  exact fun hd => h ((Nat.prime_dvd_prime_iff_eq hP.out hq).mp hd)

theorem not_dvd_neg_one : ¬ (P : ℤ) ∣ -1 := by
  rw [dvd_neg]
  exact_mod_cast hP.out.not_dvd_one

end Primes

section Local

/-- `−1` is not a square mod `3`. -/
theorem nonresidue_three : ∀ s t : ZMod 3, s ^ 2 + ((1 : ℤ) : ZMod 3) * t ^ 2 = 0 → s = 0 ∧ t = 0 := by decide

/-- `−3` is not a square mod `5`. -/
theorem nonresidue_five : ∀ s t : ZMod 5, s ^ 2 + ((3 : ℤ) : ZMod 5) * t ^ 2 = 0 → s = 0 ∧ t = 0 := by decide

/-- `−1` is not a square mod `7`. -/
theorem nonresidue_seven : ∀ s t : ZMod 7, s ^ 2 + ((1 : ℤ) : ZMod 7) * t ^ 2 = 0 → s = 0 ∧ t = 0 := by decide

/-- `−2` is not a square mod `13`. -/
theorem nonresidue_thirteen : ∀ s t : ZMod 13, s ^ 2 + ((2 : ℤ) : ZMod 13) * t ^ 2 = 0 → s = 0 ∧ t = 0 := by
  decide

/-- `ℍ[ℚ_P, −1, −1]` is anisotropic exactly at `P = 2`. -/
theorem aniso_iff_eq_two (P : ℕ) [Fact P.Prime] :
    Aniso ℚ_[P] ((-1 : ℤ) : ℚ_[P]) ((-1 : ℤ) : ℚ_[P]) ↔ P = 2 := by
  constructor
  · intro h
    by_contra h2
    exact not_aniso_odd h2 (-1) (-1) not_dvd_neg_one not_dvd_neg_one h
  · rintro rfl
    have := aniso_two
    push_cast
    exact this

/-- `ℍ[ℚ_P, −1, −3]` is anisotropic exactly at `P = 3`. -/
theorem aniso_iff_eq_three (P : ℕ) [Fact P.Prime] :
    Aniso ℚ_[P] ((-1 : ℤ) : ℚ_[P]) ((-3 : ℤ) : ℚ_[P]) ↔ P = 3 := by
  constructor
  · intro h
    by_contra h3
    by_cases h2 : P = 2
    · subst h2
      exact not_aniso_two_one_three h
    · exact not_aniso_odd h2 (-1) (-3) not_dvd_neg_one (not_dvd_neg_of_ne 3 Nat.prime_three h3) h
  · rintro rfl
    have := aniso_of_nonresidue (p := 3) 1 nonresidue_three
    push_cast at this ⊢
    exact this

/-- `ℍ[ℚ_P, −3, −5]` is anisotropic exactly at `P = 5`. -/
theorem aniso_iff_eq_five (P : ℕ) [Fact P.Prime] :
    Aniso ℚ_[P] ((-3 : ℤ) : ℚ_[P]) ((-5 : ℤ) : ℚ_[P]) ↔ P = 5 := by
  constructor
  · intro h
    by_contra h5
    by_cases h2 : P = 2
    · subst h2
      exact not_aniso_two_three_five h
    by_cases h3 : P = 3
    · subst h3
      exact not_aniso_three_three_five h
    exact not_aniso_odd h2 (-3) (-5) (not_dvd_neg_of_ne 3 Nat.prime_three h3)
      (not_dvd_neg_of_ne 5 (by norm_num) h5) h
  · rintro rfl
    have := aniso_of_nonresidue (p := 5) 3 nonresidue_five
    push_cast at this ⊢
    exact this

/-- `ℍ[ℚ_P, −1, −7]` is anisotropic exactly at `P = 7`. -/
theorem aniso_iff_eq_seven (P : ℕ) [Fact P.Prime] :
    Aniso ℚ_[P] ((-1 : ℤ) : ℚ_[P]) ((-7 : ℤ) : ℚ_[P]) ↔ P = 7 := by
  constructor
  · intro h
    by_contra h7
    by_cases h2 : P = 2
    · subst h2
      exact not_aniso_two_one_seven h
    · exact not_aniso_odd h2 (-1) (-7) not_dvd_neg_one (not_dvd_neg_of_ne 7 (by norm_num) h7) h
  · rintro rfl
    have := aniso_of_nonresidue (p := 7) 1 nonresidue_seven
    push_cast at this ⊢
    exact this

/-- `ℍ[ℚ_P, −2, −13]` is anisotropic exactly at `P = 13`. -/
theorem aniso_iff_eq_thirteen (P : ℕ) [Fact P.Prime] :
    Aniso ℚ_[P] ((-2 : ℤ) : ℚ_[P]) ((-13 : ℤ) : ℚ_[P]) ↔ P = 13 := by
  constructor
  · intro h
    by_contra h13
    by_cases h2 : P = 2
    · subst h2
      exact not_aniso_two_two_thirteen h
    · exact not_aniso_odd h2 (-2) (-13) (not_dvd_neg_of_ne 2 Nat.prime_two h2)
        (not_dvd_neg_of_ne 13 (by norm_num) h13) h
  · rintro rfl
    have := aniso_of_nonresidue (p := 13) 2 nonresidue_thirteen
    push_cast at this ⊢
    exact this

end Local

section Five

/-- **`ℍ[ℚ, −1, −1]` is definite and ramified exactly at `2`** (the Hurwitz algebra). -/
theorem isDefiniteRamifiedExactlyAt_two : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-1) 2 := by
  have := isDefiniteRamifiedExactlyAt_of_aniso_iff (-1) (-1) 2 Nat.prime_two (by norm_num) (by norm_num)
    aniso_iff_eq_two
  push_cast at this
  exact this

/-- **`ℍ[ℚ, −1, −3]` is definite and ramified exactly at `3`**. -/
theorem isDefiniteRamifiedExactlyAt_three : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-3) 3 := by
  have := isDefiniteRamifiedExactlyAt_of_aniso_iff (-1) (-3) 3 Nat.prime_three (by norm_num) (by norm_num)
    aniso_iff_eq_three
  push_cast at this
  exact this

/-- **`ℍ[ℚ, −3, −5]` is definite and ramified exactly at `5`**. -/
theorem isDefiniteRamifiedExactlyAt_five : IsDefiniteRamifiedExactlyAt (-3 : ℚ) (-5) 5 := by
  have := isDefiniteRamifiedExactlyAt_of_aniso_iff (-3) (-5) 5 (by norm_num) (by norm_num) (by norm_num)
    aniso_iff_eq_five
  push_cast at this
  exact this

/-- **`ℍ[ℚ, −1, −7]` is definite and ramified exactly at `7`**. -/
theorem isDefiniteRamifiedExactlyAt_seven : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-7) 7 := by
  have := isDefiniteRamifiedExactlyAt_of_aniso_iff (-1) (-7) 7 (by norm_num) (by norm_num) (by norm_num)
    aniso_iff_eq_seven
  push_cast at this
  exact this

/-- **`ℍ[ℚ, −2, −13]` is definite and ramified exactly at `13`**. -/
theorem isDefiniteRamifiedExactlyAt_thirteen : IsDefiniteRamifiedExactlyAt (-2 : ℚ) (-13) 13 := by
  have := isDefiniteRamifiedExactlyAt_of_aniso_iff (-2) (-13) 13 (by norm_num) (by norm_num) (by norm_num)
    aniso_iff_eq_thirteen
  push_cast at this
  exact this

end Five

end RH.CdData
