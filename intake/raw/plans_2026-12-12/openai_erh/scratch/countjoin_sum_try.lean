import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Frobenius

set_option autoImplicit false
noncomputable section
namespace RH.OpenAIERH.Join
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes OAI.NumberTheory.Transcendence.Arith NumberField

variable (N : ℕ) [NeZero N]

abbrev Kc : Type := CyclotomicField N ℚ

instance instCycKc : IsCyclotomicExtension {N} ℚ (Kc N) := CyclotomicField.isCyclotomicExtension N ℚ

def galPow : (ZMod N)ˣ ≃* Gal(Kc N/ℚ) :=
  (IsCyclotomicExtension.Rat.galEquivZMod N (Kc N)).symm

def unitOf (p : Nat.Primes) (hp : Nat.Coprime p N) : (ZMod N)ˣ := ZMod.unitOfCoprime p hp

/-- A place lies over `(p)` exactly when its residue prime is `p`. -/
theorem mem_pPlaces_iff_liesOver {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (v : FinPlace K) :
    v ∈ pPlaces K p.val ↔ v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  rw [mem_pPlaces, Ideal.liesOver_iff, v.under_int]
  constructor
  · intro h; rw [h]
  · intro h
    rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h
    simpa using h.symm

/-- The local degrees `e f` over a prime sum to `[K:ℚ]`. -/
theorem sum_deg_pPlaces {K : Type} [Field K] [NumberField K] (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.deg = Module.finrank ℚ K := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  rw [← RingOfIntegers.rank K,
    ← Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p.val : ℤ)}) (𝓞 K)]
  have hp0 : Ideal.span {(p.val : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast p.prop.ne_zero
  refine Finset.sum_bij (fun v hv => ⟨v.asIdeal, v.isPrime, (mem_pPlaces_iff_liesOver p v).1 hv⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro v₁ _ v₂ _ h
    exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
  · rintro ⟨Q, hQ⟩ -
    refine ⟨⟨Q, hQ.1, Ideal.ne_bot_of_mem_primesOver hp0 hQ⟩, (mem_pPlaces_iff_liesOver p _).2 hQ.2, rfl⟩

theorem sum_weight_pPlaces {K : Type} [Field K] [NumberField K] (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight = 1 := by
  simp only [FinPlace.place_eq, Place.weight, Place.deg_fin]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_deg_pPlaces, div_self]
  exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'

/-- `#(ℤ/(P ∩ ℤ))` is the residue prime. -/
theorem card_quot_under {K : Type} [Field K] [NumberField K] (v : FinPlace K) :
    Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = v.resPrime.val := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; rfl

theorem isArithFrobAt_iff {K : Type} [Field K] [NumberField K] (v : FinPlace K) (g : Gal(K/ℚ)) :
    IsArithFrobAt ℤ g v.asIdeal ↔ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [card_quot_under]; rfl

theorem galEquivZMod_eq_of_frob (p : Nat.Primes) (hp : Nat.Coprime p N) (v : FinPlace (Kc N))
    (hv : v.resPrime = p) (g : Gal(Kc N/ℚ)) (h : ∀ x : 𝓞 (Kc N), g • x - x ^ v.resPrime.val ∈ v.asIdeal) :
    IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) g = unitOf N p hp := by
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ (Kc N)).toInteger_isPrimitiveRoot
  have H := (isArithFrobAt_iff v g).2 h
  have hN : ((N : ℕ) : 𝓞 (Kc N)) ∉ v.asIdeal := by
    rw [v.natCast_mem, hv]
    exact (Nat.Prime.coprime_iff_not_dvd p.prop).1 hp
  have h1 := H.apply_of_pow_eq_one hζ.pow_eq_one hN
  rw [card_quot_under, MulSemiringAction.toAlgHom_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq N _ g hζ.pow_eq_one, hv,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff',
    ZMod.natCast_zmod_val] at h1
  rw [Units.ext_iff, unitOf, ZMod.coe_unitOfCoprime]
  exact h1

theorem isFrob_iff (p : Nat.Primes) (hp : Nat.Coprime p N) (v : FinPlace (Kc N)) (hv : v.resPrime = p)
    (g : Gal(Kc N/ℚ)) : IsFrob v g ↔ g = galPow N (unitOf N p hp) := by
  constructor
  · rintro ⟨-, h⟩
    rw [galPow, MulEquiv.eq_symm_apply]
    exact galEquivZMod_eq_of_frob N p hp v hv g h
  · rintro rfl
    have : Fact p.val.Prime := ⟨p.prop⟩
    have : v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := ⟨by rw [v.under_int, hv]⟩
    refine ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p.val (Kc N) v.asIdeal
      ((Nat.Prime.coprime_iff_not_dvd p.prop).1 hp), ?_⟩
    have : Finite (𝓞 (Kc N) ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have : IsGalois ℚ (Kc N) := IsCyclotomicExtension.isGalois {N} ℚ (Kc N)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(Kc N/ℚ) v.asIdeal
    have hσ' := (isArithFrobAt_iff v σ).1 hσ
    have hσeq : σ = galPow N (unitOf N p hp) := by
      rw [galPow, MulEquiv.eq_symm_apply]
      exact galEquivZMod_eq_of_frob N p hp v hv σ hσ'
    rw [← hσeq]
    exact hσ'

end RH.OpenAIERH.Join
