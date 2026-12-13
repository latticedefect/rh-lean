import Vendor.Dec12.IndexTwo
import Theorems.Thm_RH_GluedGenus_index_galE
import Theorems.Thm_RH_GluedGenus_isOpen_galE
import Theorems.Thm_RH_GluedGenus_sqrtNeg_sq
import Theorems.Thm_RH_GluedGenus_frob_rootOfUnity
import Vendor.Dec13.Cyclotomic16

/-!
# What grh-compact's fields see of `Gal(ℚ̄/ℚ)`

grh-compact's `sphericalCompat_std` attaches `ℓ`-adic representations of `Gal(Ω/E)` to eigenforms on the definite unitary
group over a CM field `E` with `WeilData E`, and `WeilData` extends `StablyUnram E`: `E` contains a primitive 5040th root of
unity. The two routes to `DeligneDelta` and the rank-16 holonomy go through such an `E`. Here:
* `signedPerm_sq_add_add_one_ne_zero`: no signed permutation matrix `J` has `J² + J + 1 = 0`. A `ℤ[ω]`-structure on a
  lattice is an isometry `J` with `J² + J + 1 = 0`, and the isometries of `D16⁺` are signed permutations of the
  coordinates, so `D16⁺` carries none: the rank-16 genus is not a genus of Hermitian `ℤ[ω]`-lattices.
* `frob_fixes_primitiveRoot_iff`, `frob_of_fixes_root5040`: a Frobenius element at `p ∤ N` fixes a primitive `N`-th root
  of unity exactly when `p ≡ 1 (mod N)`; so a Frobenius element inside `Gal(ℚ̄/E)` for such an `E` lies over `2, 3, 5, 7`
  or over a prime `p ≡ 1 (mod 5040)`.
* `twist_eq_on_fixer`, `trace_twist_frob`, `deligneDelta_twist`: a representation `ρ` of `Gal(ℚ̄/ℚ)` and its twist `ρ'` by
  the sign of `ℚ(√-3)` are equal on every `Gal(ℚ̄/ℚ(ζ_N))` with `3 ∣ N`, and `tr ρ'(σ) = -tr ρ(σ)` at every Frobenius
  element at `p ≡ 2 (mod 3)`. So what an admissible `E` sees does not tell `ρ_Δ` from `ρ_Δ ⊗ χ₋₃`.
-/

set_option autoImplicit false

namespace RH.RhoDelta

open RH.GluedGenus RH.Rank16Holonomy

/-! ## `D16⁺` has no `ℤ[ω]`-structure -/

/-- The signed permutation matrix of `π` and signs `s`: column `j` is `s j • e_{π j}`. -/
def signedPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = π j then s j else 0

theorem signedPerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (i j : Fin n) :
    signedPerm π s i j = if i = π j then s j else 0 := rfl

theorem signedPerm_sq_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (i j : Fin n) :
    (signedPerm π s ^ 2) i j = if i = π (π j) then s (π j) * s j else 0 := by
  rw [sq, Matrix.mul_apply, Finset.sum_eq_single (π j)]
  · by_cases h : i = π (π j) <;> simp [signedPerm, h]
  · intro k _ hk
    simp [signedPerm, hk]
  · simp

/-- **No signed permutation is a cube root of unity without fixed vectors.** For every `n > 0`, permutation `π` and signs
`s j = ±1`, the signed permutation matrix `J` has `J² + J + 1 ≠ 0`. The isometries of `D16⁺` are signed permutations (they
preserve its roots `±eᵢ ± eⱼ`), so `D16⁺` has no `ℤ[ω]`-structure. On the proof path it is the check of route (a) through
Hermitian `ℤ[ω]`-lattices over `ℚ(√-3)`: the class `D16⁺` of the rank-16 genus is not one. -/
theorem signedPerm_sq_add_add_one_ne_zero {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) : signedPerm π s ^ 2 + signedPerm π s + 1 ≠ 0 := by
  intro h
  let j : Fin n := ⟨0, hn⟩
  by_cases hj : π j = j
  · have e := congrFun (congrFun h j) j
    have hjj : j = π (π j) := by rw [hj, hj]
    rw [Matrix.add_apply, Matrix.add_apply, signedPerm_sq_apply, signedPerm_apply, if_pos hjj, if_pos hj.symm,
      Matrix.one_apply_eq, Matrix.zero_apply, hj] at e
    rcases hs j with h1 | h1 <;> rw [h1] at e <;> norm_num at e
  · have e := congrFun (congrFun h (π j)) j
    have h2 : ¬ π j = π (π j) := fun h' => hj (π.injective h').symm
    rw [Matrix.add_apply, Matrix.add_apply, signedPerm_sq_apply, signedPerm_apply, if_neg h2, if_pos rfl,
      Matrix.one_apply_ne hj, Matrix.zero_apply, zero_add, add_zero] at e
    rcases hs j with h1 | h1 <;> rw [h1] at e <;> norm_num at e

/-! ## The Frobenius elements an admissible field contains -/

/-- **A Frobenius element fixes a primitive `N`-th root of unity exactly over `p ≡ 1 (mod N)`.** For `σ` a Frobenius
element at a prime `p ∤ N` and `ζ` a primitive `N`-th root of unity in `ℚ̄`, `σ ζ = ζ ↔ p ≡ 1 (mod N)`. On the proof path
it says which Frobenius elements lie in `Gal(ℚ̄/E)` when `E` contains `ζ`. -/
theorem frob_fixes_primitiveRoot_iff {σ : Field.absoluteGaloisGroup ℚ} {p N : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (hσ : IsFrobeniusAt σ p) {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ = ζ ↔ p ≡ 1 [MOD N] := by
  rw [frob_rootOfUnity hp hσ hpN hζ.pow_eq_one]
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hpN (dvd_zero p))
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hp.one_le, ← hζ.pow_eq_one_iff_dvd]
  constructor
  · intro h
    rw [hp1, pow_succ] at h
    exact (mul_eq_right₀ hζ0).1 h
  · intro h
    rw [hp1, pow_succ, h, one_mul]

/-- **The Frobenius elements in `Gal(ℚ̄/E)` for `E ∋ ζ₅₀₄₀`.** If `σ` fixes a primitive 5040th root of unity and is a
Frobenius element at the prime `p`, then `p ∈ {2, 3, 5, 7}` or `p ≡ 1 (mod 5040)`. Every field to which grh-compact's
`sphericalCompat_std` applies contains such a root (`StablyUnram`), so its representations carry Frobenius traces only
over these primes. On the proof path it is why that theorem alone reaches `Gal(ℚ̄/ℚ)` only up to a twist. -/
theorem frob_of_fixes_root5040 {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 5040)
    (hfix : (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ = ζ) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p ≡ 1 [MOD 5040] := by
  by_cases hd : p ∣ 5040
  · have h5040 : (5040 : ℕ) = 2 ^ 4 * 3 ^ 2 * 5 * 7 := by norm_num
    rw [h5040] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow hd)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hd)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hd))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((frob_fixes_primitiveRoot_iff hp hd hσ hζ).1 hfix))))

/-! ## The twist by the sign of `ℚ(√-3)` -/

open scoped Classical in
/-- The sign of `Gal(ℚ̄/ℚ)/Gal(ℚ̄/ℚ(√-D))` with values in `ℚ̄_ℓˣ`: `1` on `Gal(ℚ̄/ℚ(√-D))`, `-1` off it. -/
noncomputable def signChar (ℓ : ℕ) [Fact ℓ.Prime] {D : ℕ} (hD : 0 < D) : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ where
  toFun σ := if σ ∈ galE D then 1 else -1
  map_one' := by simp [(galE D).one_mem]
  map_mul' σ τ := by
    have h := Subgroup.mul_mem_iff_of_index_two (index_galE hD) (a := σ) (b := τ)
    by_cases hσ : σ ∈ galE D <;> by_cases hτ : τ ∈ galE D <;> simp [hσ, hτ, h]

theorem signChar_of_mem (ℓ : ℕ) [Fact ℓ.Prime] {D : ℕ} (hD : 0 < D) {σ : Field.absoluteGaloisGroup ℚ}
    (h : σ ∈ galE D) : signChar ℓ hD σ = 1 := by
  simp [signChar, h]

theorem signChar_of_not_mem (ℓ : ℕ) [Fact ℓ.Prime] {D : ℕ} (hD : 0 < D) {σ : Field.absoluteGaloisGroup ℚ}
    (h : σ ∉ galE D) : signChar ℓ hD σ = -1 := by
  simp [signChar, h]

theorem continuous_signChar (ℓ : ℕ) [Fact ℓ.Prime] {D : ℕ} (hD : 0 < D) :
    Continuous fun σ => ((signChar ℓ hD σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) := by
  have hcl : IsClosed (galE D : Set (Field.absoluteGaloisGroup ℚ)) :=
    Subgroup.isClosed_of_isOpen _ (isOpen_galE D)
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ galE D
  · have h : (fun σ => ((signChar ℓ hD σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) =ᶠ[nhds g]
        fun _ => (1 : PadicAlgCl ℓ) :=
      Filter.eventuallyEq_of_mem ((isOpen_galE D).mem_nhds hg) fun x hx => by
        simp only [signChar_of_mem ℓ hD hx, Units.val_one]
    exact continuousAt_const.congr h.symm
  · have h : (fun σ => ((signChar ℓ hD σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) =ᶠ[nhds g]
        fun _ => (-1 : PadicAlgCl ℓ) :=
      Filter.eventuallyEq_of_mem (hcl.isOpen_compl.mem_nhds hg) fun x hx => by
        simp only [signChar_of_not_mem ℓ hD hx, Units.val_neg, Units.val_one]
    exact continuousAt_const.congr h.symm

/-- Scalars in `GL_n(ℚ̄_ℓ)`. -/
noncomputable def scalarGL (n ℓ : ℕ) [Fact ℓ.Prime] :
    (PadicAlgCl ℓ)ˣ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) :=
  Units.map (Matrix.scalar (Fin n) : PadicAlgCl ℓ →+* _).toMonoidHom

theorem scalarGL_val {n ℓ : ℕ} [Fact ℓ.Prime] (c : (PadicAlgCl ℓ)ˣ) :
    ((scalarGL n ℓ c : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.scalar (Fin n) (c : PadicAlgCl ℓ) := rfl

theorem scalarGL_comm {n ℓ : ℕ} [Fact ℓ.Prime] (c : (PadicAlgCl ℓ)ˣ)
    (X : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) : scalarGL n ℓ c * X = X * scalarGL n ℓ c :=
  Units.ext (by
    rw [Units.val_mul, Units.val_mul, scalarGL_val]
    exact Matrix.scalar_commute _ (fun r => Commute.all _ r) _)

/-- `ρ ⊗ χ`: `σ ↦ χ(σ) ρ(σ)`, for a representation `ρ` into `GL_n(ℚ̄_ℓ)` and a character `χ`. -/
noncomputable def twist {G : Type*} [Group G] {n ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : G →* (PadicAlgCl ℓ)ˣ) : G →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) where
  toFun σ := scalarGL n ℓ (χ σ) * ρ σ
  map_one' := by simp
  map_mul' σ τ := by
    rw [map_mul χ, map_mul, map_mul ρ, mul_assoc (scalarGL n ℓ (χ σ)) (ρ σ), ← mul_assoc (ρ σ),
      ← scalarGL_comm (χ τ) (ρ σ)]
    simp only [mul_assoc]

theorem twist_apply {G : Type*} [Group G] {n ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : G →* (PadicAlgCl ℓ)ˣ) (σ : G) :
    ((twist ρ χ σ : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      (χ σ : PadicAlgCl ℓ) • (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  show ((scalarGL n ℓ (χ σ) * ρ σ : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) :
    Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = _
  rw [Units.val_mul, scalarGL_val, Matrix.scalar_apply]
  exact (Matrix.smul_eq_diagonal_mul _ _).symm

/-- `(2η + 1)² = -3` for `η² + η + 1 = 0`, so `2η + 1 = ±√-3`. -/
theorem sqrtNeg_three_eq {η : AlgebraicClosure ℚ} (hη : η ^ 2 + η + 1 = 0) :
    sqrtNeg 3 = 2 * η + 1 ∨ sqrtNeg 3 = -(2 * η + 1) := by
  have h : (sqrtNeg 3 - (2 * η + 1)) * (sqrtNeg 3 + (2 * η + 1)) = 0 := by
    have h3 := sqrtNeg_sq 3
    push_cast at h3
    linear_combination h3 - 4 * hη
  rcases mul_eq_zero.1 h with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- **The twist is invisible on `Gal(ℚ̄/ℚ(ζ_N))`, `3 ∣ N`.** If `σ` fixes a primitive `N`-th root of unity with `3 ∣ N`, it
fixes `√-3`, so `ρ ⊗ χ₋₃` and `ρ` agree at `σ`. On the proof path: every field of grh-compact's theorem contains `ζ₅₀₄₀`,
and `3 ∣ 5040`. -/
theorem twist_eq_on_fixer {n ℓ : ℕ} [Fact ℓ.Prime] (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    {N : ℕ} (hN : 0 < N) (h3 : 3 ∣ N) {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ N)
    (σ : Field.absoluteGaloisGroup ℚ)
    (hfix : (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ = ζ) :
    twist ρ (signChar ℓ (D := 3) three_pos) σ = ρ σ := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  obtain ⟨k, rfl⟩ := h3
  have hη : IsPrimitiveRoot (ζ ^ k) 3 := hζ.pow hN (by ring)
  have hη2 : (ζ ^ k) ^ 2 + ζ ^ k + 1 = 0 := by
    have := hη.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using this
  have hτη : τ (ζ ^ k) = ζ ^ k := by rw [map_pow]; exact congrArg (· ^ k) hfix
  have hmem : σ ∈ galE 3 := by
    show σ • sqrtNeg 3 = sqrtNeg 3
    show τ (sqrtNeg 3) = sqrtNeg 3
    rcases sqrtNeg_three_eq hη2 with h | h <;> rw [h]
    · rw [map_add, map_mul, map_one, map_ofNat, hτη]
    · rw [map_neg, map_add, map_mul, map_one, map_ofNat, hτη]
  apply Units.ext
  rw [twist_apply, signChar_of_mem ℓ three_pos hmem]
  simp

/-- **The twist changes the sign of the trace at `p ≡ 2 (mod 3)`.** At a Frobenius element `σ` at a prime `p ≡ 2 (mod 3)`,
`σ` sends `√-3` to `-√-3`, so `tr (ρ ⊗ χ₋₃)(σ) = -tr ρ(σ)`. On the proof path: these Frobenius elements lie in no
`Gal(ℚ̄/E)` with `ζ₃ ∈ E`, and at them the two representations differ. -/
theorem trace_twist_frob {n ℓ : ℕ} [Fact ℓ.Prime] (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsFrobeniusAt σ p) :
    Matrix.trace ((twist ρ (signChar ℓ (D := 3) three_pos) σ :
        Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      -Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  set s := sqrtNeg 3 with hs
  have hs2 : s ^ 2 = -3 := by rw [hs, sqrtNeg_sq]; norm_num
  let η : AlgebraicClosure ℚ := (s - 1) / 2
  have hη2 : η ^ 2 + η + 1 = 0 := by
    simp only [η]
    field_simp
    linear_combination hs2
  have hη3 : η ^ 3 = 1 := by linear_combination (η - 1) * hη2
  have hp3' : ¬ p ∣ 3 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
    omega
  have hτη : τ η = η ^ p := frob_rootOfUnity hp hσ hp3' hη3
  have hηp : η ^ p = η ^ 2 := by
    rw [← Nat.div_add_mod p 3, hp3, pow_add, pow_mul, hη3, one_pow, one_mul]
  have hsη : s = 2 * η + 1 := by simp only [η]; field_simp; ring
  have hτs : τ s = -s := by
    have : τ s = 2 * τ η + 1 := by
      rw [hsη, map_add, map_mul, map_one, map_ofNat]
    rw [this, hτη, hηp, hsη]
    linear_combination 2 * hη2
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs2
    norm_num at hs2
  have hnot : σ ∉ galE 3 := by
    intro hm
    have hfix : τ s = s := hm
    rw [hτs] at hfix
    exact hs0 (by linear_combination -hfix / 2)
  rw [twist_apply, signChar_of_not_mem ℓ three_pos hnot, Matrix.trace_smul]
  simp

/-- **`DeligneDelta` and its twist.** If `ρ` witnesses `DeligneDelta ℓ` with exceptional set `S`, then `ρ' = ρ ⊗ χ₋₃` is
continuous, equal to `ρ` on every `Gal(ℚ̄/ℚ(ζ_N))` with `3 ∣ N`, and has trace `-τ(p)` at every Frobenius element at
`p ≡ 2 (mod 3)`, `p ∉ S`. So the restrictions of `ρ` to the fields of grh-compact's theorem (all containing `ζ₅₀₄₀`) do not
fix the traces `τ(p)` at those primes. On the proof path it is the input that route (b) leaves after grh-compact and a
descent: the twist at the primes `p ≢ 1 (mod 5040)`. -/
theorem deligneDelta_twist (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) :
    ∃ (ρ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ),
      Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
      Continuous (fun σ => (ρ' σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
      (∀ N, 0 < N → 3 ∣ N → ∀ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ N → ∀ σ : Field.absoluteGaloisGroup ℚ,
        (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ = ζ → ρ' σ = ρ σ) ∧
      (∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
        Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (tau p)) ∧
      (∀ p, p.Prime → p ∉ S → p % 3 = 2 → ∀ σ, IsFrobeniusAt σ p →
        Matrix.trace (ρ' σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = -algebraMap ℚ (PadicAlgCl ℓ) (tau p)) := by
  obtain ⟨ρ, S, hc, htr⟩ := hD
  refine ⟨ρ, twist ρ (signChar ℓ (D := 3) three_pos), S, hc, ?_, fun N hN h3 ζ hζ σ hfix =>
    twist_eq_on_fixer ρ hN h3 hζ σ hfix, htr, fun p hp hpS hp3 σ hσ => ?_⟩
  · have : (fun σ => ((twist ρ (signChar ℓ (D := 3) three_pos) σ : Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) = fun σ =>
        ((signChar ℓ (D := 3) three_pos σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) •
          (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := funext fun σ => twist_apply ρ _ σ
    rw [this]
    exact (continuous_signChar ℓ three_pos).smul hc
  · rw [trace_twist_frob ρ hp hp3 hσ, htr p hp hpS σ hσ]

end RH.RhoDelta

#print axioms RH.RhoDelta.signedPerm_sq_apply
#print axioms RH.RhoDelta.signedPerm_sq_add_add_one_ne_zero
#print axioms RH.RhoDelta.frob_fixes_primitiveRoot_iff
#print axioms RH.RhoDelta.frob_of_fixes_root5040
#print axioms RH.RhoDelta.signChar_of_mem
#print axioms RH.RhoDelta.signChar_of_not_mem
#print axioms RH.RhoDelta.continuous_signChar
#print axioms RH.RhoDelta.scalarGL_comm
#print axioms RH.RhoDelta.twist_apply
#print axioms RH.RhoDelta.sqrtNeg_three_eq
#print axioms RH.RhoDelta.twist_eq_on_fixer
#print axioms RH.RhoDelta.trace_twist_frob
#print axioms RH.RhoDelta.deligneDelta_twist
