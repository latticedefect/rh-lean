import Vendor.Whole.Dec15.CdData.RamifiedExactly

/-!
# The two families: `(−1, −p)` for `p ≡ 3 mod 4` and `(−3, −p)` for `p ≡ 2 mod 3`

`ℍ[ℚ, −1, −p]` for a prime `p ≡ 3 (mod 4)`, and `ℍ[ℚ, −3, −p]` for an odd prime `p ≡ 2 (mod 3)`, are definite and
ramified exactly at `p` (and `∞`): `isDefiniteRamifiedExactlyAt_neg_one_family`, `isDefiniteRamifiedExactlyAt_neg_three_family`.
These are the algebras of the record's orders `Lam1 k` (`p = 4k + 3`) and `Lam0 k` (`p = 3k + 2`).

* **at `p`, the non-residues** (`sq_add_sq_eq_zero_of_mod_four`, `sq_add_three_sq_eq_zero_of_mod_three`): `−1` is not a
  square mod `p ≡ 3 (mod 4)` (Mathlib's `ZMod.exists_sq_eq_neg_one_iff`); `−3` is not a square mod `p ≡ 2 (mod 3)`, since
  `x² = −3` makes `ω = (x − 1)/2` a cube root of unity `≠ 1`, so `3 ∣ p − 1`. Then `aniso_of_nonresidue`;
* **at odd `ℓ ∤ 3p`**: `not_aniso_odd`;
* **at `2`**: `x₀² = a x₁² + b x₂² − ab x₃²` has a solution `≡ 1 (mod 8)` for each residue of `p` mod `8`, lifted by Hensel;
  **at `3`** for `(−3, −p)`: `−p ≡ 1 (mod 3)`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra
open scoped Quaternion

namespace RH.CdData

section Residues

variable {p : ℕ} [hp : Fact p.Prime]

/-- **`−1` is not a square mod `p ≡ 3 (mod 4)`**: `s² + t² = 0` only at `0`. -/
theorem sq_add_sq_eq_zero_of_mod_four (hp4 : p % 4 = 3) (s t : ZMod p)
    (h : s ^ 2 + ((1 : ℤ) : ZMod p) * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  rw [Int.cast_one, one_mul] at h
  by_cases ht : t = 0
  · subst ht
    rw [zero_pow two_ne_zero, add_zero] at h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h, rfl⟩
  · exfalso
    have hst : s ^ 2 = -t ^ 2 := by linear_combination h
    have hsq : IsSquare (-1 : ZMod p) := ⟨s / t, by
      rw [div_mul_div_comm, ← pow_two, ← pow_two, hst, neg_div, div_self (pow_ne_zero 2 ht)]⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4

/-- **`−3` is not a square mod an odd prime `p ≡ 2 (mod 3)`**: `s² + 3t² = 0` only at `0`. A square root `x` of `−3`
makes `ω = (x − 1)/2` a cube root of unity other than `1`, so `3 ∣ p − 1`. -/
theorem sq_add_three_sq_eq_zero_of_mod_three (hp3 : p % 3 = 2) (hp2 : p ≠ 2) (s t : ZMod p)
    (h : s ^ 2 + ((3 : ℤ) : ZMod p) * t ^ 2 = 0) : s = 0 ∧ t = 0 := by
  have h3 : ((3 : ℤ) : ZMod p) = 3 := by push_cast; rfl
  rw [h3] at h
  by_cases ht : t = 0
  · subst ht
    rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h, rfl⟩
  · exfalso
    have hp1 := hp.out.two_le
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h0
      have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    set x := s / t with hxdef
    have hx : x ^ 2 = -3 := by
      have hst : s ^ 2 = -3 * t ^ 2 := by linear_combination h
      rw [hxdef, div_pow, hst, neg_mul, neg_div, mul_div_assoc, div_self (pow_ne_zero 2 ht), mul_one]
    set ω := (x - 1) / 2 with hωdef
    have hω : ω ^ 2 + ω + 1 = 0 := by
      have h4 : (4 : ZMod p) * (ω ^ 2 + ω + 1) = x ^ 2 + 3 := by
        rw [hωdef]
        field_simp
        ring
      rw [hx, neg_add_cancel] at h4
      have h40 : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      exact (mul_eq_zero.mp h4).resolve_left h40
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have hω1 : ω ≠ 1 := by
      intro h1
      rw [h1] at hω
      apply h3ne
      linear_combination hω
    have hω0 : ω ≠ 0 := by
      intro h0
      rw [h0] at hω3
      norm_num at hω3
    have hord : orderOf ω = 3 := orderOf_eq_prime hω3 hω1
    have hdvd : orderOf ω ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hω0)
    rw [hord] at hdvd
    omega

end Residues

section Families

/-- **`(−1, −p)`, `p ≡ 3 (mod 4)`, is anisotropic exactly at `p`.** -/
theorem aniso_iff_neg_one_family (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) (P : ℕ) [Fact P.Prime] :
    Aniso ℚ_[P] ((-1 : ℤ) : ℚ_[P]) ((-(p : ℤ) : ℤ) : ℚ_[P]) ↔ P = p := by
  have hp1 := hp.two_le
  constructor
  · intro h
    by_contra hPp
    by_cases h2 : P = 2
    · subst h2
      have h8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases h8 with h8 | h8
      · obtain ⟨z, hz⟩ := exists_sq_two (-1 * 2 ^ 2 + -(p : ℤ) * 1 ^ 2 - -1 * -(p : ℤ) * 0 ^ 2)
          (by ring_nf; omega)
        exact not_aniso_of_int_sq (-1) (-(p : ℤ)) 2 1 0 z hz (by ring_nf; omega) h
      · obtain ⟨z, hz⟩ := exists_sq_two (-1 * 0 ^ 2 + -(p : ℤ) * 1 ^ 2 - -1 * -(p : ℤ) * 0 ^ 2)
          (by ring_nf; omega)
        exact not_aniso_of_int_sq (-1) (-(p : ℤ)) 0 1 0 z hz (by ring_nf; omega) h
    · exact not_aniso_odd h2 (-1) (-(p : ℤ)) not_dvd_neg_one (not_dvd_neg_of_ne p hp hPp) h
  · intro hPp
    subst hPp
    have := aniso_of_nonresidue (p := P) 1 (sq_add_sq_eq_zero_of_mod_four hp4)
    push_cast at this ⊢
    exact this

/-- **`(−3, −p)`, `p ≡ 2 (mod 3)` odd, is anisotropic exactly at `p`.** -/
theorem aniso_iff_neg_three_family (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (hp2 : p ≠ 2) (P : ℕ) [Fact P.Prime] :
    Aniso ℚ_[P] ((-3 : ℤ) : ℚ_[P]) ((-(p : ℤ) : ℤ) : ℚ_[P]) ↔ P = p := by
  have hp1 := hp.two_le
  constructor
  · intro h
    by_contra hPp
    by_cases h2 : P = 2
    · subst h2
      have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
        have : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
        omega
      rcases h8 with h8 | h8 | h8 | h8
      · obtain ⟨z, hz⟩ := exists_sq_two (-3 * 1 ^ 2 + -(p : ℤ) * 2 ^ 2 - -3 * -(p : ℤ) * 0 ^ 2)
          (by ring_nf; omega)
        exact not_aniso_of_int_sq (-3) (-(p : ℤ)) 1 2 0 z hz (by ring_nf; omega) h
      · obtain ⟨z, hz⟩ := exists_sq_two (-3 * 2 ^ 2 + -(p : ℤ) * 1 ^ 2 - -3 * -(p : ℤ) * 0 ^ 2)
          (by ring_nf; omega)
        exact not_aniso_of_int_sq (-3) (-(p : ℤ)) 2 1 0 z hz (by ring_nf; omega) h
      · obtain ⟨z, hz⟩ := exists_sq_two (-3 * 0 ^ 2 + -(p : ℤ) * 0 ^ 2 - -3 * -(p : ℤ) * 1 ^ 2)
          (by ring_nf; omega)
        exact not_aniso_of_int_sq (-3) (-(p : ℤ)) 0 0 1 z hz (by ring_nf; omega) h
      · obtain ⟨z, hz⟩ := exists_sq_two (-3 * 0 ^ 2 + -(p : ℤ) * 1 ^ 2 - -3 * -(p : ℤ) * 0 ^ 2)
          (by ring_nf; omega)
        exact not_aniso_of_int_sq (-3) (-(p : ℤ)) 0 1 0 z hz (by ring_nf; omega) h
    by_cases h3 : P = 3
    · subst h3
      obtain ⟨z, hz⟩ := exists_sq_of_odd (p := 3) (by norm_num)
        (-3 * 0 ^ 2 + -(p : ℤ) * 1 ^ 2 - -3 * -(p : ℤ) * 0 ^ 2) (by push_cast; ring_nf; omega)
      exact not_aniso_of_int_sq (-3) (-(p : ℤ)) 0 1 0 z hz (by ring_nf; omega) h
    exact not_aniso_odd h2 (-3) (-(p : ℤ)) (not_dvd_neg_of_ne 3 Nat.prime_three h3)
      (not_dvd_neg_of_ne p hp hPp) h
  · intro hPp
    subst hPp
    have := aniso_of_nonresidue (p := P) 3 (sq_add_three_sq_eq_zero_of_mod_three hp3 hp2)
    push_cast at this ⊢
    exact this

/-- **`ℍ[ℚ, −1, −p]` for a prime `p ≡ 3 (mod 4)` is definite and ramified exactly at `p`.** -/
theorem isDefiniteRamifiedExactlyAt_neg_one_family (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) :
    IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-(p : ℚ)) p := by
  have := isDefiniteRamifiedExactlyAt_of_aniso_iff (-1) (-(p : ℤ)) p hp (by norm_num)
    (by have := hp.pos; omega) (aniso_iff_neg_one_family p hp hp4)
  push_cast at this
  exact this

/-- **`ℍ[ℚ, −3, −p]` for an odd prime `p ≡ 2 (mod 3)` is definite and ramified exactly at `p`.** -/
theorem isDefiniteRamifiedExactlyAt_neg_three_family (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (hp2 : p ≠ 2) :
    IsDefiniteRamifiedExactlyAt (-3 : ℚ) (-(p : ℚ)) p := by
  have := isDefiniteRamifiedExactlyAt_of_aniso_iff (-3) (-(p : ℤ)) p hp (by norm_num)
    (by have := hp.pos; omega) (aniso_iff_neg_three_family p hp hp3 hp2)
  push_cast at this
  exact this

end Families

end RH.CdData
