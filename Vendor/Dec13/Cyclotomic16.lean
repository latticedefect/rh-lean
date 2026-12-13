-- VENDORED from intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Cyclotomic16): the module laid out at Gate A as Plans.Dec13.Cyclotomic16, minus the
-- declarations frozen in ['Def_U64_Cyclotomic16'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec13.Rank16Defs
import Definitions.Def_U64_Cyclotomic16
import Definitions.Def_U64_Rank16Defs

/-!
# The `ℓ`-adic cyclotomic character of `Gal(ℚ̄/ℚ)`, continuous, with value `p` at Frobenius

`cyclotomicAt ℓ : CyclotomicAt ℓ`, from Mathlib's `cyclotomicCharacter` (`Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean`):
continuity in the Krull topology (it is trivial on the open subgroup fixing `ℚ(μ_{ℓⁿ})` modulo `ℓⁿ`) and the value `p` at
every Frobenius over `p ≠ ℓ` (`σ` acts on the `ℓⁿ`-th roots of unity by `ζ ↦ ζ^p`, since they stay distinct modulo a prime
over `p`). The block `ε` of the rank-16 representations.
-/

set_option autoImplicit false

namespace RH.Rank16Holonomy

open RH.GluedGenus

/-- In a domain, two `m`-th roots of unity congruent modulo an ideal `Q` with `m ∉ Q` are equal. This is why a Frobenius at
`p ≠ ℓ` acts on the `ℓⁿ`-th roots of unity by `ζ ↦ ζ^p` exactly, not only modulo a prime over `p`. -/
theorem eq_of_pow_eq_one_of_sub_mem_vendored {R : Type*} [CommRing R] [IsDomain R] (Q : Ideal R) {m : ℕ}
    (hm : (m : R) ∉ Q) {x y : R} (hx : x ^ m = 1) (hy : y ^ m = 1) (hxy : x - y ∈ Q) : x = y := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (by simp)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hyk : y * y ^ k = 1 := by rw [← pow_succ']; exact hy
  have hω1 : (x * y ^ k) ^ (k + 1) = 1 := by
    rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm k (k + 1), pow_mul, hy, one_pow]
  have hωQ : x * y ^ k - 1 ∈ Q := by
    have : x * y ^ k - 1 = (x - y) * y ^ k := by rw [sub_mul, hyk]
    rw [this]; exact Q.mul_mem_right _ hxy
  by_cases h : x * y ^ k = 1
  · calc x = x * (y * y ^ k) := by rw [hyk, mul_one]
      _ = y * (x * y ^ k) := by ring
      _ = y := by rw [h, mul_one]
  · exfalso
    have hsum : ∑ i ∈ Finset.range (k + 1), (x * y ^ k) ^ i = 0 := by
      have := mul_geom_sum (x * y ^ k) (k + 1)
      rw [hω1, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)
    apply hm
    have hmk : Ideal.Quotient.mk Q (x * y ^ k) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk Q), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hωQ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (Ideal.Quotient.mk Q) hsum
    simpa [map_sum, map_pow, hmk] using this

/-- A Frobenius element at `p ≠ ℓ` sends every `ℓⁿ`-th root of unity `ζ` of `ℚ̄` to `ζ^p`: the Frobenius value of the
cyclotomic character. -/
theorem frob_apply_of_pow_eq_one_vendored {σ : Field.absoluteGaloisGroup ℚ} {p ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) {n : ℕ} {ζ : AlgebraicClosure ℚ}
    (hζ : ζ ^ (ℓ ^ n) = 1) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ = ζ ^ p := by
  obtain ⟨Q, -, hu, hF⟩ := (isFrobeniusAt_iff_vendored hp).1 hσ
  have hint : IsIntegral ℤ ζ := by
    refine IsIntegral.of_pow (pow_pos hℓ.pos n) ?_
    rw [hζ]; exact isIntegral_one
  let z : Zbar := ⟨ζ, hint⟩
  have hz : z ^ (ℓ ^ n) = 1 := Subtype.ext (by simpa [z] using hζ)
  have hm : ((ℓ ^ n : ℕ) : Zbar) ∉ Q := by
    intro h
    have h' : ((ℓ ^ n : ℕ) : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.under, Ideal.mem_comap]; simpa using h
    rw [hu, Ideal.mem_span_singleton] at h'
    have h'' : p ∣ ℓ ^ n := by exact_mod_cast h'
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 (hp.dvd_of_dvd_pow h''))
  have key := eq_of_pow_eq_one_of_sub_mem_vendored Q hm (x := restrictToZbar σ z) (y := z ^ p)
    (by rw [← map_pow, hz, map_one]) (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) (hF z)
  have := congrArg (algebraMap Zbar (AlgebraicClosure ℚ)) key
  rw [algebraMap_restrictToZbar_vendored] at this
  simpa [z] using this




/-- `cycZl ℓ` is continuous for the Krull topology. -/
theorem continuous_cycZl_vendored (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (cycZl ℓ) :=
  cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ)

/-- A ring automorphism of `ℚ̄` acting by `t ↦ t^p` on every `ℓⁿ`-th root of unity has cyclotomic character `p`. -/
theorem cyclotomicCharacter_eq_natCast_vendored (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ)
    (g : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ)
    (hg : ∀ (n : ℕ) (t : AlgebraicClosure ℚ), t ^ (ℓ ^ n) = 1 → g t = t ^ p) :
    ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = p := by
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  rw [map_natCast, cyclotomicCharacter.toZModPow]
  symm
  apply modularCyclotomicCharacter.unique
  intro t ht
  have ht' : (t : AlgebraicClosure ℚ) ^ (ℓ ^ n) = 1 := by
    rw [mem_rootsOfUnity] at ht
    rw [← Units.val_pow_eq_pow_val, ht, Units.val_one]
  rw [hg n _ ht', ZMod.val_natCast, ← pow_eq_pow_mod p ht']

/-- `cycZl ℓ` takes the value `p` at every Frobenius element over `p ≠ ℓ`. -/
theorem cycZl_frob_vendored (ℓ : ℕ) [Fact ℓ.Prime] {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsFrobeniusAt σ p) :
    ((cycZl ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = p :=
  cyclotomicCharacter_eq_natCast_vendored ℓ p _ fun _ _ ht => frob_apply_of_pow_eq_one_vendored hp Fact.out hpℓ hσ ht

/-- The inclusion `ℤ_ℓ → ℚ̄_ℓ`, through `ℚ_ℓ`. -/
noncomputable def zlToAlgCl (ℓ : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ] →+* PadicAlgCl ℓ :=
  (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp PadicInt.Coe.ringHom

/-- **The cyclotomic character.** -/
theorem cyclotomicAt_vendored (ℓ : ℕ) [Fact ℓ.Prime] : CyclotomicAt ℓ := by
  refine ⟨(Units.map (zlToAlgCl ℓ).toMonoidHom).comp (cycZl ℓ), ?_, ?_⟩
  · have h1 : Continuous (zlToAlgCl ℓ) :=
      (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val
    exact h1.comp (Units.continuous_val.comp (continuous_cycZl_vendored ℓ))
  · intro p hp hpℓ σ hσ
    show zlToAlgCl ℓ _ = _
    rw [cycZl_frob_vendored ℓ hp hpℓ hσ, map_natCast]

end RH.Rank16Holonomy
