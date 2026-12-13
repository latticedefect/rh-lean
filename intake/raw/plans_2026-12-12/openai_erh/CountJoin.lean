import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Frobenius

/-!
# The join: OpenAI's Frobenius-class count is Alpöge's character sums

Both outside proofs bound one object, a count of primes in a Frobenius class at a level (`NOTES.md`, "Deeper").
- OpenAI counts on the Galois side: `mass g p`, the weight of the places over `p` whose arithmetic Frobenius is `g`
  (`IsFrob`, `Primes/Frob.lean`), times local weights (`primeWeight = mass · dLog`).
- Alpöge counts on the character side: `sumLamChi χ y = Σ_{n≤y} Λ(n) χ(n) (y/n − 1)⁺`, summed over the characters of a
  level into `Gm` (`plans_2026-11-20/alpo_skeleton/Skeleton.lean`).

On `ℚ(ζ_N)` the two are one count:
- the Frobenius at `p ∤ N` is `σ_p : ζ ↦ ζ^p` (`isFrob_iff`);
- the place weights over `p` sum to `1` (`sum_weight_pPlaces`);
- so `mass g p` is `1` exactly at `g = σ_p` (`mass_galPow`);
- by orthogonality it is `φ(N)⁻¹ Σ_χ χ(a)⁻¹ χ(p)` (`mass_eq_charSum`).

Summed against any weight, OpenAI's count in the class of `a` is `φ(N)⁻¹ Σ_χ χ(a)⁻¹` times the character sums
(`frobCount_eq_charSums`). With the Riesz weight, those sums are the prime part of Alpöge's `sumLamChi`
(`frobRiesz_eq_sumLamChi`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Join

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes OAI.NumberTheory.Transcendence.Arith NumberField Polynomial

variable (N : ℕ) [NeZero N]

/-- `ℚ(ζ_N)`. -/
abbrev Kc : Type := CyclotomicField N ℚ

instance instCycKc : IsCyclotomicExtension {N} ℚ (Kc N) := CyclotomicField.isCyclotomicExtension N ℚ

instance instRootsC : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod N)ˣ) := by
  have : NeZero ((Monoid.exponent (ZMod N)ˣ : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

/-- `a ↦ σ_a`, the automorphism of `ℚ(ζ_N)` with `σ_a ζ = ζ^a` (Mathlib's `galEquivZMod`, inverted). -/
def galPow : (ZMod N)ˣ ≃* Gal(Kc N/ℚ) :=
  (IsCyclotomicExtension.Rat.galEquivZMod N (Kc N)).symm

/-- `p` as a unit mod `N`, for `p` prime to `N`. -/
def unitOf (p : Nat.Primes) (hp : Nat.Coprime p N) : (ZMod N)ˣ := ZMod.unitOfCoprime p hp

/-- `#(ℤ/(P ∩ ℤ))` is the residue prime of the place. -/
theorem card_quot_under {K : Type} [Field K] [NumberField K] (v : FinPlace K) :
    Nat.card (ℤ ⧸ v.asIdeal.under ℤ) = v.resPrime.val := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; rfl

/-- Mathlib's `IsArithFrobAt ℤ g P` is the second half of their `IsFrob`: `g x ≡ x^p mod P` for all `x`. -/
theorem isArithFrobAt_iff {K : Type} [Field K] [NumberField K] (v : FinPlace K) (g : Gal(K/ℚ)) :
    IsArithFrobAt ℤ g v.asIdeal ↔ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [card_quot_under]; rfl

/-- On `ℚ(ζ_N)`, at a place over `p ∤ N`, a `g` with `g x ≡ x^p mod P` for all `x` has `galEquivZMod g = [p]`. -/
theorem galEquivZMod_eq_of_frob (p : Nat.Primes) (hp : Nat.Coprime p N) (v : FinPlace (Kc N))
    (hv : v.resPrime = p) (g : Gal(Kc N/ℚ))
    (h : ∀ x : 𝓞 (Kc N), g • x - x ^ v.resPrime.val ∈ v.asIdeal) :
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

/-- At a prime `p ∤ N`, the arithmetic Frobenius (their `IsFrob`) at every place of `ℚ(ζ_N)` over `p` is `σ_p`, and only
`σ_p`. On the proof path: class field theory for `ℚ(ζ_N)`, the dictionary between OpenAI's Galois-side count and the
Dirichlet characters. -/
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

/-- A place lies over `(p)` exactly when its residue prime is `p`. -/
theorem mem_pPlaces_iff_liesOver {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (v : FinPlace K) :
    v ∈ pPlaces K p.val ↔ v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  rw [mem_pPlaces, Ideal.liesOver_iff, v.under_int]
  constructor
  · intro h; rw [h]
  · intro h
    rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h
    simpa using h.symm

/-- The local degrees `e f` of the places over a prime sum to `[K:ℚ]` (Mathlib's
`Ideal.sum_ramification_inertia_eq_finrank` over `ℤ`). -/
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
    exact ⟨⟨Q, hQ.1, Ideal.ne_bot_of_mem_primesOver hp0 hQ⟩, (mem_pPlaces_iff_liesOver p _).2 hQ.2, rfl⟩

/-- The place weights `deg/[K:ℚ]` over a prime sum to `1` (the fundamental identity `Σ e f = [K:ℚ]`). On the proof path:
the total mass of a prime. -/
theorem sum_weight_pPlaces {K : Type} [Field K] [NumberField K] (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight = 1 := by
  simp only [FinPlace.place_eq, Place.weight, Place.deg_fin]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_deg_pPlaces, div_self]
  exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'

open scoped Classical in
/-- At `p ∤ N`, OpenAI's `mass g p` on `ℚ(ζ_N)` is `1` at `g = σ_p` and `0` elsewhere. -/
theorem mass_galPow (p : Nat.Primes) (hp : Nat.Coprime p N) (g : Gal(Kc N/ℚ)) :
    mass g p = if g = galPow N (unitOf N p hp) then 1 else 0 := by
  unfold mass
  split_ifs with h
  · have hset : frobPlaces g p = pPlaces (Kc N) p.val := by
      ext v
      rw [mem_frobPlaces, mem_pPlaces]
      constructor
      · rintro ⟨hv, -⟩; rw [hv]
      · intro hv
        have hv' : v.resPrime = p := Subtype.ext hv
        exact ⟨hv', (isFrob_iff N p hp v hv' g).2 h⟩
    rw [hset]
    exact sum_weight_pPlaces p
  · refine Finset.sum_eq_zero fun v hv => ?_
    rw [mem_frobPlaces] at hv
    exact absurd ((isFrob_iff N p hp v hv.1 g).1 hv.2) h

/-- **The count in Dirichlet characters.** At `p ∤ N`, `mass σ_a p = φ(N)⁻¹ Σ_χ χ(a)⁻¹ χ(p)` over the Dirichlet characters
mod `N`. On the proof path: the Galois-side count of OpenAI as the character sums of Alpöge's levels. -/
theorem mass_eq_charSum (p : Nat.Primes) (hp : Nat.Coprime p N) (a : (ZMod N)ˣ) :
    ((mass (galPow N a) p : ℝ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N)⁻¹ * χ (p.val : ZMod N) := by
  classical
  rw [mass_galPow N p hp, DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit]
  have htot : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos N)).ne'
  have hiff : galPow N a = galPow N (unitOf N p hp) ↔ (a : ZMod N) = (p.val : ZMod N) := by
    rw [(galPow N).injective.eq_iff, unitOf, Units.ext_iff, ZMod.coe_unitOfCoprime]
  by_cases h : (a : ZMod N) = (p.val : ZMod N)
  · rw [if_pos (hiff.2 h), if_pos h]; push_cast; field_simp
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]; simp

/-- **The join.** For primes prime to `N` and any weights `w`, OpenAI's Frobenius-class count in the class of `a` on
`ℚ(ζ_N)` is `φ(N)⁻¹ Σ_χ χ(a)⁻¹` times the character sums `Σ_p χ(p) w(p)`. On the proof path: OpenAI's prime excess
(`Scale.Excess`, with `w = dLog` on a band) and Alpöge's windowed counts (`Gm`, with Riesz weights) bound one quantity. -/
theorem frobCount_eq_charSums (S : Finset Nat.Primes) (hS : ∀ p ∈ S, Nat.Coprime p N) (a : (ZMod N)ˣ)
    (w : Nat.Primes → ℂ) :
    ∑ p ∈ S, ((mass (galPow N a) p : ℝ) : ℂ) * w p =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N)⁻¹ * ∑ p ∈ S, χ (p.val : ZMod N) * w p := by
  rw [Finset.sum_congr rfl fun p hp => by rw [mass_eq_charSum N p (hS p hp) a]]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun p _ => by ring

/-- OpenAI's `primeWeight` count in the class of `a` on `ℚ(ζ_N)`, as character sums with the weight `dLog`. -/
theorem primeWeight_eq_charSums (S : Finset Nat.Primes) (hS : ∀ p ∈ S, Nat.Coprime p N) (a : (ZMod N)ˣ) :
    ∑ p ∈ S, ((primeWeight (galPow N a) p : ℝ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        χ (a : ZMod N)⁻¹ * ∑ p ∈ S, χ (p.val : ZMod N) * ((dLog p : ℝ) : ℂ) := by
  rw [← frobCount_eq_charSums N S hS a]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [primeWeight]; push_cast; ring

/-! ## Alpöge's side: the Riesz sums -/

/-- Alpöge's twisted Riesz sum `Σ_{n≤y} Λ(n) χ(n) (y/n − 1)⁺`, as `sumLamChi` in
`plans_2026-11-20/alpo_skeleton/Skeleton.lean` (restated here: that file's imports are not built in this checkout). -/
def sumLamChi (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod N) * ((max (y / n - 1) 0 : ℝ) : ℂ)

/-- Its prime part: `Σ_{p≤y} χ(p) log p (y/p − 1)⁺`. -/
def primeRiesz (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
    ((Real.log n : ℝ) : ℂ) * χ (n : ZMod N) * ((max (y / n - 1) 0 : ℝ) : ℂ)

omit [NeZero N] in
/-- `sumLamChi` is its prime part plus the higher prime powers. -/
theorem sumLamChi_eq_prime_add (χ : DirichletCharacter ℂ N) (y : ℝ) :
    sumLamChi N χ y = primeRiesz N χ y +
      ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod N) * ((max (y / n - 1) 0 : ℝ) : ℂ) := by
  unfold sumLamChi primeRiesz
  rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hn).2]

/-- The primes `p ≤ y` prime to `N`. -/
def rieszPrimes (y : ℝ) : Finset Nat.Primes :=
  (((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun n => Nat.Coprime n N)).subtype Nat.Prime

/-- The Riesz weight `log p · (y/p − 1)⁺`. -/
def rieszWeight (y : ℝ) (p : Nat.Primes) : ℂ :=
  ((Real.log p.val : ℝ) : ℂ) * ((max (y / p.val - 1) 0 : ℝ) : ℂ)

/-- **The join with Alpöge's sums.** OpenAI's Frobenius-class count on `ℚ(ζ_N)` with the Riesz weight, over the primes
`p ≤ y` prime to `N`, is `φ(N)⁻¹ Σ_χ χ(a)⁻¹ · primeRiesz χ y`, the prime part of Alpöge's `sumLamChi`. The primes dividing
`N` drop out on the character side, since `χ(p) = 0` there. On the proof path: the two outside proofs' counts are the same
count. -/
theorem frobRiesz_eq_sumLamChi (a : (ZMod N)ˣ) (y : ℝ) :
    ∑ p ∈ rieszPrimes N y, ((mass (galPow N a) p : ℝ) : ℂ) * rieszWeight y p =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N)⁻¹ * primeRiesz N χ y := by
  rw [frobCount_eq_charSums N (rieszPrimes N y)
    (fun p hp => (Finset.mem_filter.1 (Finset.mem_subtype.1 hp)).2) a]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  congr 1
  set T := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime with hT
  set g : ℕ → ℂ := fun n => χ (n : ZMod N) * (((Real.log n : ℝ) : ℂ) * ((max (y / n - 1) 0 : ℝ) : ℂ)) with hg
  have h1 : ∑ p ∈ rieszPrimes N y, χ (p.val : ZMod N) * rieszWeight y p =
      ∑ n ∈ (T.filter (fun n => Nat.Coprime n N)).filter Nat.Prime, g n :=
    Finset.sum_subtype_eq_sum_filter g
  have h2 : (T.filter (fun n => Nat.Coprime n N)).filter Nat.Prime = T.filter (fun n => Nat.Coprime n N) :=
    Finset.filter_true_of_mem fun n hn => (Finset.mem_filter.1 (Finset.mem_filter.1 hn).1).2
  have h3 : ∑ n ∈ T.filter (fun n => Nat.Coprime n N), g n = ∑ n ∈ T, g n := by
    refine Finset.sum_filter_of_ne fun n hn hne => ?_
    by_contra hc
    apply hne
    have hu : ¬ IsUnit (n : ZMod N) := by rwa [ZMod.isUnit_iff_coprime]
    simp only [hg, MulChar.map_nonunit χ hu, zero_mul]
  rw [h1, h2, h3]
  unfold primeRiesz
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [hg]; ring

end RH.OpenAIERH.Join
