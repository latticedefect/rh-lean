import Vendor.Whole.Dec15.CdData.LocalDivision
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.FieldTheory.Finite.Basic

/-!
# The reduced norm over the completions of `ℚ`

`RH.CdData.isDefiniteRamifiedExactlyAt_iff` reduces `IsDefiniteRamifiedExactlyAt a b q` to anisotropy of the reduced norm
over each completion `ℚ_v`. This file moves that question to `ℚ_p` and gives the tools for it:

* **anisotropy** (`Aniso`, `aniso_iff_coords`, `aniso_map`): `nrd` on `ℍ[K, a, b]` has no nonzero zero, in coordinates
  `x₀² − a x₁² − b x₂² + ab x₃²`, and the same over any field isomorphic to `K`;
* **places are primes** (`mem_asIdeal_iff`, `aniso_adicCompletion_iff`): for a finite place `v` of `ℚ` with prime
  `p = primesEquiv v`, `q ∈ v` exactly when `p = q`, and anisotropy over `v.adicCompletion ℚ` is anisotropy over `ℚ_p`
  (Mathlib's `Rat.HeightOneSpectrum.adicCompletion.padicEquiv`);
* **square roots by Hensel** (`exists_sq_eq_of_norm`): `r ∈ ℤ_p` with `‖a² − r‖ < ‖2a‖²` for some `a` is a square.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra IsDedekindDomain NumberField Polynomial
open scoped Quaternion

namespace RH.CdData

section Aniso

/-- **Anisotropy**: the reduced norm on `ℍ[K, a, b]` has no nonzero zero. -/
def Aniso (K : Type*) [Field K] (a b : K) : Prop := ∀ y : ℍ[K, a, b], nrd y = 0 → y = 0

/-- Anisotropy in coordinates: `x₀² − a x₁² − b x₂² + ab x₃² = 0` only at `0`. -/
theorem aniso_iff_coords (K : Type*) [Field K] (a b : K) :
    Aniso K a b ↔ ∀ x₀ x₁ x₂ x₃ : K, x₀ ^ 2 - a * x₁ ^ 2 - b * x₂ ^ 2 + a * b * x₃ ^ 2 = 0 →
      x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  constructor
  · intro h x₀ x₁ x₂ x₃ hx
    have h0 := h ⟨x₀, x₁, x₂, x₃⟩ hx
    exact ⟨congrArg QuaternionAlgebra.re h0, congrArg QuaternionAlgebra.imI h0, congrArg QuaternionAlgebra.imJ h0,
      congrArg QuaternionAlgebra.imK h0⟩
  · intro h y hy
    obtain ⟨h0, h1, h2, h3⟩ := h y.re y.imI y.imJ y.imK hy
    ext <;> simp [h0, h1, h2, h3]

/-- Anisotropy is invariant under field isomorphism. -/
theorem aniso_map {K L : Type*} [Field K] [Field L] (φ : K ≃+* L) (a b : K) :
    Aniso K a b ↔ Aniso L (φ a) (φ b) := by
  rw [aniso_iff_coords, aniso_iff_coords]
  constructor
  · intro h y₀ y₁ y₂ y₃ hy
    have h' := h (φ.symm y₀) (φ.symm y₁) (φ.symm y₂) (φ.symm y₃) (by
      apply φ.injective
      simp only [map_add, map_sub, map_mul, map_pow, RingEquiv.apply_symm_apply, map_zero]
      exact hy)
    simpa using h'
  · intro h x₀ x₁ x₂ x₃ hx
    have hφ : φ (x₀ ^ 2 - a * x₁ ^ 2 - b * x₂ ^ 2 + a * b * x₃ ^ 2) = 0 := by rw [hx, map_zero]
    simp only [map_add, map_sub, map_mul, map_pow] at hφ
    have h' := h (φ x₀) (φ x₁) (φ x₂) (φ x₃) hφ
    simpa using h'

end Aniso

section Places

open Rat.HeightOneSpectrum

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- **A finite place contains `q` exactly when its prime is `q`.** -/
theorem mem_asIdeal_iff (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) (hq : q.Prime) :
    ((q : 𝓞 ℚ) ∈ v.asIdeal) ↔ (primesEquiv v : ℕ) = q := by
  have h1 : natGenerator v ∣ q ↔ ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) q,
      Ideal.apply_mem_of_equiv_iff]
  rw [← h1]
  show natGenerator v ∣ q ↔ natGenerator v = q
  constructor
  · intro h
    exact (Nat.prime_dvd_prime_iff_eq (prime_natGenerator v) hq).mp h
  · intro h
    rw [h]

/-- **Anisotropy over `ℚ_v` is anisotropy over `ℚ_p`**, `p` the prime of `v`. -/
theorem aniso_adicCompletion_iff (v : HeightOneSpectrum (𝓞 ℚ)) (a b : ℚ) :
    Aniso (v.adicCompletion ℚ) (algebraMap ℚ _ a) (algebraMap ℚ _ b) ↔
      Aniso ℚ_[(primesEquiv v : ℕ)] (a : ℚ_[(primesEquiv v : ℕ)]) (b : ℚ_[(primesEquiv v : ℕ)]) := by
  have := aniso_map (adicCompletion.padicEquiv v).toRingEquiv (algebraMap ℚ _ a) (algebraMap ℚ _ b)
  rw [this]
  have ha : (adicCompletion.padicEquiv v).toRingEquiv (algebraMap ℚ (v.adicCompletion ℚ) a) =
      (a : ℚ_[(primesEquiv v : ℕ)]) := by
    exact ((adicCompletion.padicEquiv v).commutes a).trans (eq_ratCast _ a)
  have hb : (adicCompletion.padicEquiv v).toRingEquiv (algebraMap ℚ (v.adicCompletion ℚ) b) =
      (b : ℚ_[(primesEquiv v : ℕ)]) := by
    exact ((adicCompletion.padicEquiv v).commutes b).trans (eq_ratCast _ b)
  rw [ha, hb]

end Places

section Hensel

variable {p : ℕ} [Fact p.Prime]

/-- **Square roots by Hensel**: if `‖a² − r‖ < ‖2a‖²` for some `a ∈ ℤ_p`, then `r` is a square in `ℤ_p`. -/
theorem exists_sq_eq_of_norm (r a : ℤ_[p]) (h : ‖a ^ 2 - r‖ < ‖2 * a‖ ^ 2) : ∃ z : ℤ_[p], z ^ 2 = r := by
  have e1 : (X ^ 2 - C r : ℤ_[p][X]).aeval a = a ^ 2 - r := by simp
  have e2 : (X ^ 2 - C r : ℤ_[p][X]).derivative.aeval a = 2 * a := by
    simp
    left
    norm_num
  have hF : ‖(X ^ 2 - C r : ℤ_[p][X]).aeval a‖ < ‖(X ^ 2 - C r : ℤ_[p][X]).derivative.aeval a‖ ^ 2 := by
    rw [e1, e2]
    exact h
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (X ^ 2 - C r : ℤ_[p][X])) (a := a) hF
  refine ⟨z, ?_⟩
  simpa [sub_eq_zero] using hz

end Hensel

end RH.CdData
