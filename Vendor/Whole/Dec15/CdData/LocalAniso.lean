import Vendor.Whole.Dec15.CdData.LocalForms

/-!
# Anisotropy at the ramified prime

At `v = q'` the reduced norm of each of the five algebras has no nonzero zero over `ℚ_{q'}`:

* **scaling** (`exists_scaled`): a nonzero vector of `ℚ_p⁴` scales into `ℤ_p⁴` with a coordinate equal to `1`;
* **reduction mod `p`** (`toZMod_eq_zero_iff`): `y ∈ ℤ_p` reduces to `0` exactly when `p ∣ y`;
* **descent** (`descent_nonresidue`, `aniso_of_nonresidue`): if `−c` is not a square mod `p` (`s² + c t² = 0` only at
  `0` in `𝔽_p`), then `x₀² + c x₁² + p(x₂² + c x₃²)` has no nonzero zero over `ℚ_p`. Mod `p` the first two coordinates
  are divisible by `p`; dividing by `p`, so are the last two; so a unit coordinate is impossible. This is `ℍ[ℚ, −c, −p]`;
* **the Hurwitz algebra at `2`** (`aniso_two`): `x₀² + x₁² + x₂² + x₃²` has no nonzero zero over `ℚ_2`, since four squares
  in `ℤ/8`, one of them `1`, never sum to `0`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra
open scoped Quaternion

namespace RH.CdData

section Scaling

variable {p : ℕ} [Fact p.Prime]

/-- **Scaling into `ℤ_p`**: a nonzero vector of `ℚ_p⁴` has a nonzero multiple in `ℤ_p⁴` with a coordinate `1`. -/
theorem exists_scaled (x : Fin 4 → ℚ_[p]) (hx : x ≠ 0) :
    ∃ t : ℚ_[p], t ≠ 0 ∧ (∀ i, ‖t * x i‖ ≤ 1) ∧ ∃ i₀, t * x i₀ = 1 := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  have hx0 : x i₀ ≠ 0 := by
    intro h0
    apply hx
    funext j
    have := hi₀ j (Finset.mem_univ j)
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.mp this
  refine ⟨(x i₀)⁻¹, inv_ne_zero hx0, fun j => ?_, i₀, inv_mul_cancel₀ hx0⟩
  rw [norm_mul, norm_inv]
  have hpos : 0 < ‖x i₀‖ := norm_pos_iff.mpr hx0
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hi₀ j (Finset.mem_univ j)

/-- `y ∈ ℤ_p` reduces to `0` mod `p` exactly when `p ∣ y`. -/
theorem toZMod_eq_zero_iff (y : ℤ_[p]) : PadicInt.toZMod y = 0 ↔ (p : ℤ_[p]) ∣ y := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem not_dvd_one_padic : ¬ (p : ℤ_[p]) ∣ 1 := by
  intro h
  have := (PadicInt.norm_lt_one_iff_dvd (1 : ℤ_[p])).mpr h
  rw [norm_one] at this
  exact lt_irrefl _ this

end Scaling

section Descent

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Descent.** If `s² + c t² = 0` only at `0` in `𝔽_p`, then `y₀² + c y₁² + p(y₂² + c y₃²) = 0` in `ℤ_p` forces `p` to
divide every `yᵢ`. -/
theorem descent_nonresidue (c : ℤ) (hc : ∀ s t : ZMod p, s ^ 2 + (c : ZMod p) * t ^ 2 = 0 → s = 0 ∧ t = 0)
    (y₀ y₁ y₂ y₃ : ℤ_[p]) (h : y₀ ^ 2 + c * y₁ ^ 2 + p * (y₂ ^ 2 + c * y₃ ^ 2) = 0) :
    (p : ℤ_[p]) ∣ y₀ ∧ (p : ℤ_[p]) ∣ y₁ ∧ (p : ℤ_[p]) ∣ y₂ ∧ (p : ℤ_[p]) ∣ y₃ := by
  have h1 := congrArg PadicInt.toZMod h
  simp only [map_add, map_mul, map_pow, map_intCast, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
    map_zero] at h1
  obtain ⟨h0', h1'⟩ := hc _ _ h1
  obtain ⟨z₀, rfl⟩ := (toZMod_eq_zero_iff y₀).mp h0'
  obtain ⟨z₁, rfl⟩ := (toZMod_eq_zero_iff y₁).mp h1'
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h2 : (p : ℤ_[p]) * ((p : ℤ_[p]) * (z₀ ^ 2 + c * z₁ ^ 2) + (y₂ ^ 2 + c * y₃ ^ 2)) = 0 := by
    rw [← h]
    ring
  have h3 := (mul_eq_zero.mp h2).resolve_left hp0
  have h4 := congrArg PadicInt.toZMod h3
  simp only [map_add, map_mul, map_pow, map_intCast, map_natCast, ZMod.natCast_self, zero_mul, zero_add,
    map_zero] at h4
  obtain ⟨h2', h3'⟩ := hc _ _ h4
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, (toZMod_eq_zero_iff y₂).mp h2', (toZMod_eq_zero_iff y₃).mp h3'⟩

/-- **Anisotropy at the ramified prime.** If `−c` is not a square mod `p`, the reduced norm of `ℍ[ℚ_p, −c, −p]`,
`x₀² + c x₁² + p x₂² + cp x₃²`, has no nonzero zero. -/
theorem aniso_of_nonresidue (c : ℤ) (hc : ∀ s t : ZMod p, s ^ 2 + (c : ZMod p) * t ^ 2 = 0 → s = 0 ∧ t = 0) :
    Aniso ℚ_[p] (-(c : ℚ_[p])) (-(p : ℚ_[p])) := by
  rw [aniso_iff_coords]
  intro x₀ x₁ x₂ x₃ hF
  by_contra hne
  have hx : ![x₀, x₁, x₂, x₃] ≠ 0 := by
    intro h0
    apply hne
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    have e2 := congrFun h0 2
    have e3 := congrFun h0 3
    simp at e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3⟩
  obtain ⟨t, ht0, hle, i₀, hi₀⟩ := exists_scaled _ hx
  have hle0 : ‖t * x₀‖ ≤ 1 := by simpa using hle 0
  have hle1 : ‖t * x₁‖ ≤ 1 := by simpa using hle 1
  have hle2 : ‖t * x₂‖ ≤ 1 := by simpa using hle 2
  have hle3 : ‖t * x₃‖ ≤ 1 := by simpa using hle 3
  set y₀ : ℤ_[p] := ⟨t * x₀, hle0⟩
  set y₁ : ℤ_[p] := ⟨t * x₁, hle1⟩
  set y₂ : ℤ_[p] := ⟨t * x₂, hle2⟩
  set y₃ : ℤ_[p] := ⟨t * x₃, hle3⟩
  have hy : y₀ ^ 2 + c * y₁ ^ 2 + p * (y₂ ^ 2 + c * y₃ ^ 2) = 0 := by
    apply Subtype.ext
    show (t * x₀) ^ 2 + (c : ℚ_[p]) * (t * x₁) ^ 2 + (p : ℚ_[p]) * ((t * x₂) ^ 2 + (c : ℚ_[p]) * (t * x₃) ^ 2) = 0
    have : (t * x₀) ^ 2 + (c : ℚ_[p]) * (t * x₁) ^ 2 + (p : ℚ_[p]) * ((t * x₂) ^ 2 + (c : ℚ_[p]) * (t * x₃) ^ 2) =
        t ^ 2 * (x₀ ^ 2 - -(c : ℚ_[p]) * x₁ ^ 2 - -(p : ℚ_[p]) * x₂ ^ 2 + -(c : ℚ_[p]) * -(p : ℚ_[p]) * x₃ ^ 2) := by
      ring
    rw [this, hF, mul_zero]
  obtain ⟨d₀, d₁, d₂, d₃⟩ := descent_nonresidue c hc y₀ y₁ y₂ y₃ hy
  have hunit : ∃ y : ℤ_[p], (y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃) ∧ y = 1 := by
    fin_cases i₀
    · exact ⟨y₀, Or.inl rfl, Subtype.ext (by simpa using hi₀)⟩
    · exact ⟨y₁, Or.inr (Or.inl rfl), Subtype.ext (by simpa using hi₀)⟩
    · exact ⟨y₂, Or.inr (Or.inr (Or.inl rfl)), Subtype.ext (by simpa using hi₀)⟩
    · exact ⟨y₃, Or.inr (Or.inr (Or.inr rfl)), Subtype.ext (by simpa using hi₀)⟩
  obtain ⟨y, hyw, hy1⟩ := hunit
  apply not_dvd_one_padic (p := p)
  rw [← hy1]
  rcases hyw with rfl | rfl | rfl | rfl
  · exact d₀
  · exact d₁
  · exact d₂
  · exact d₃

end Descent

section Two

/-- Four squares in `ℤ/8`, one of them `1`, never sum to `0`. -/
theorem four_sq_zmod8 : ∀ s₀ s₁ s₂ s₃ : ZMod 8, (s₀ = 1 ∨ s₁ = 1 ∨ s₂ = 1 ∨ s₃ = 1) →
    s₀ ^ 2 + s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 ≠ 0 := by
  decide

/-- **The Hurwitz algebra is ramified at `2`**: `x₀² + x₁² + x₂² + x₃²` has no nonzero zero over `ℚ_2`. -/
theorem aniso_two : Aniso ℚ_[2] (-1) (-1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [aniso_iff_coords]
  intro x₀ x₁ x₂ x₃ hF
  by_contra hne
  have hx : ![x₀, x₁, x₂, x₃] ≠ 0 := by
    intro h0
    apply hne
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    have e2 := congrFun h0 2
    have e3 := congrFun h0 3
    simp at e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3⟩
  obtain ⟨t, ht0, hle, i₀, hi₀⟩ := exists_scaled _ hx
  have hle0 : ‖t * x₀‖ ≤ 1 := by simpa using hle 0
  have hle1 : ‖t * x₁‖ ≤ 1 := by simpa using hle 1
  have hle2 : ‖t * x₂‖ ≤ 1 := by simpa using hle 2
  have hle3 : ‖t * x₃‖ ≤ 1 := by simpa using hle 3
  set y₀ : ℤ_[2] := ⟨t * x₀, hle0⟩
  set y₁ : ℤ_[2] := ⟨t * x₁, hle1⟩
  set y₂ : ℤ_[2] := ⟨t * x₂, hle2⟩
  set y₃ : ℤ_[2] := ⟨t * x₃, hle3⟩
  have hy : y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 0 := by
    apply Subtype.ext
    show (t * x₀) ^ 2 + (t * x₁) ^ 2 + (t * x₂) ^ 2 + (t * x₃) ^ 2 = 0
    have : (t * x₀) ^ 2 + (t * x₁) ^ 2 + (t * x₂) ^ 2 + (t * x₃) ^ 2 =
        t ^ 2 * (x₀ ^ 2 - -1 * x₁ ^ 2 - -1 * x₂ ^ 2 + -1 * -1 * x₃ ^ 2) := by ring
    rw [this, hF, mul_zero]
  have h8 := congrArg (PadicInt.toZModPow (p := 2) 3) hy
  simp only [map_add, map_pow, map_zero] at h8
  have hone : PadicInt.toZModPow (p := 2) 3 y₀ = 1 ∨ PadicInt.toZModPow (p := 2) 3 y₁ = 1 ∨
      PadicInt.toZModPow (p := 2) 3 y₂ = 1 ∨ PadicInt.toZModPow (p := 2) 3 y₃ = 1 := by
    fin_cases i₀
    · left
      rw [show y₀ = 1 from Subtype.ext (by simpa using hi₀), map_one]
    · right; left
      rw [show y₁ = 1 from Subtype.ext (by simpa using hi₀), map_one]
    · right; right; left
      rw [show y₂ = 1 from Subtype.ext (by simpa using hi₀), map_one]
    · right; right; right
      rw [show y₃ = 1 from Subtype.ext (by simpa using hi₀), map_one]
  exact four_sq_zmod8 _ _ _ _ hone h8

end Two

end RH.CdData
