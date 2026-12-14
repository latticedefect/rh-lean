import Mathlib
import Definitions.Def_U64_SSGenus
import Theorems.Thm_RH_GluedGenus_heckeAt_ssGenus_self
import Definitions.Def_RH_Lattice_MassFormula

/-!
# Ogg on the shtuka: its Frobenius at its own prime, and the Monster's primes

The supersingular genus `RH.GluedGenus.ssGenus p K N …` is the genus on which the shtuka is the gluing at `p`. Its own
operator at `p` is Frobenius on the supersingular places (`heckeAt_ssGenus_self`). This file reads that operator at every
level `N`:

* it is the identity exactly when Frobenius fixes every supersingular place (`Tp_eq_one_iff`, `FlipTrivial`;
  `Tp p K N …` is `heckeAt (ssGenus p K N …) p` by `rfl`, `Tp_eq`);
* given Frobenius as an involution `σ` of the places, its odd vectors are the `v` with `v (σ i) = −v i`
  (`flipOdd_iff`). There is a nonzero one exactly when the flip is not trivial (`exists_flipOdd_iff`).

Ogg's theorem, with the Monster's primes, enters as the node `Ogg`: at level 1, over an algebraically closed field
of characteristic `p`, Frobenius fixes every supersingular place exactly when `p ∈ monsterPrimes`. From it:
- at a Monster prime the shtuka's operator at its own prime is the identity and has no odd vector (`ogg_monster`);
- at every other prime it has one (`ogg_not_monster`).

`monsterOrder` is the Monster's order as a number, with its factorisation and prime support (`monsterOrder_eq`,
`primeFactors_monsterOrder`).
-/

set_option autoImplicit false

namespace RH.OggShtuka

open RH.GluedGenus ModularCurve CerednikDrinfeld Matrix

section Flip

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
  (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)

/-- Frobenius fixes every supersingular place at level `N`. -/
def FlipTrivial : Prop :=
  ∀ x : ↥(ssPlaces p N K), frobOnPlacesGeomLevel K N data hKr x.1 = x.1

variable [Fintype ↥(ssPlaces p N K)]
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1)

/-- The shtuka's operator at its own prime, `heckeAt (ssGenus p K N …) p`, as a matrix on the supersingular places
(`Tp_eq`). -/
noncomputable def Tp : Matrix ↥(ssPlaces p N K) ↥(ssPlaces p N K) ℚ :=
  heckeAt (ssGenus p K N data hKr hlegs hw) p

theorem Tp_eq : Tp p K N data hKr hlegs hw = heckeAt (ssGenus p K N data hKr hlegs hw) p := rfl

open Classical in
/-- `T_p` is the flip's matrix: its `(i, j)` entry is `1` when Frobenius sends `i` to `j`, and `0` otherwise. -/
theorem Tp_apply (i j : ↥(ssPlaces p N K)) :
    Tp p K N data hKr hlegs hw i j = if frobOnPlacesGeomLevel K N data hKr i.1 = j.1 then 1 else 0 := by
  rw [Tp, heckeAt_ssGenus_self]
  simp only [ssFrobMatrixC, Matrix.of_apply]
  split_ifs <;> simp

/-- **The shtuka's operator at its own prime is the identity exactly when Frobenius fixes every supersingular place.**
On the proof path: the gluing at `p` of the supersingular genus is trivial exactly when the flip is. -/
theorem Tp_eq_one_iff [DecidableEq ↥(ssPlaces p N K)] :
    Tp p K N data hKr hlegs hw = 1 ↔ FlipTrivial p K N data hKr := by
  constructor
  · intro h x
    have hx := congrFun (congrFun h x) x
    rw [Tp_apply, Matrix.one_apply_eq] at hx
    by_contra hne
    rw [if_neg hne] at hx
    norm_num at hx
  · intro h
    ext i j
    rw [Tp_apply, Matrix.one_apply, h i]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun e => hij (Subtype.ext e)), if_neg hij]

/-- **The shtuka's operator at its own prime acts by the flip.** If Frobenius on the supersingular places is the
permutation `σ`, then `(T_p v) i = v (σ i)`. -/
theorem Tp_mulVec (σ : Equiv.Perm ↥(ssPlaces p N K))
    (hσ : ∀ x, frobOnPlacesGeomLevel K N data hKr x.1 = (σ x).1) (v : ↥(ssPlaces p N K) → ℚ)
    (i : ↥(ssPlaces p N K)) :
    (Tp p K N data hKr hlegs hw *ᵥ v) i = v (σ i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Tp_apply, hσ i]
  rw [Fintype.sum_eq_single (σ i)]
  · simp
  · intro j hj
    rw [if_neg (fun e => hj (Subtype.ext e).symm)]
    simp

/-- **Flip-odd vectors.** With Frobenius the permutation `σ`, `T_p v = −v` exactly when `v (σ i) = −v i` for every `i`. -/
theorem flipOdd_iff (σ : Equiv.Perm ↥(ssPlaces p N K))
    (hσ : ∀ x, frobOnPlacesGeomLevel K N data hKr x.1 = (σ x).1) (v : ↥(ssPlaces p N K) → ℚ) :
    Tp p K N data hKr hlegs hw *ᵥ v = -v ↔ ∀ i, v (σ i) = -v i := by
  constructor
  · intro h i
    have := congrFun h i
    rwa [Tp_mulVec p K N data hKr hlegs hw σ hσ] at this
  · intro h
    funext i
    rw [Tp_mulVec p K N data hKr hlegs hw σ hσ, h i]
    rfl

/-- **A trivial flip has no odd vector.** If Frobenius fixes every supersingular place, `T_p v = −v` forces `v = 0`. -/
theorem flipOdd_eq_zero (h : FlipTrivial p K N data hKr) (v : ↥(ssPlaces p N K) → ℚ)
    (hv : Tp p K N data hKr hlegs hw *ᵥ v = -v) : v = 0 := by
  classical
  rw [(Tp_eq_one_iff p K N data hKr hlegs hw).2 h, Matrix.one_mulVec] at hv
  funext i
  have := congrFun hv i
  simp only [Pi.neg_apply] at this
  simp only [Pi.zero_apply]
  linarith

/-- **The odd sector is nonzero exactly when the flip is not trivial.** With Frobenius an involution `σ` of the
supersingular places, some nonzero `v` has `T_p v = −v` exactly when some place is moved. On the proof path: the
shtuka's operator at its own prime has an odd sector exactly where Ogg's condition fails. -/
theorem exists_flipOdd_iff (σ : Equiv.Perm ↥(ssPlaces p N K))
    (hσ : ∀ x, frobOnPlacesGeomLevel K N data hKr x.1 = (σ x).1) (hinv : ∀ x, σ (σ x) = x) :
    (∃ v : ↥(ssPlaces p N K) → ℚ, v ≠ 0 ∧ Tp p K N data hKr hlegs hw *ᵥ v = -v) ↔
      ¬ FlipTrivial p K N data hKr := by
  classical
  constructor
  · rintro ⟨v, hv0, hv⟩ htriv
    exact hv0 (flipOdd_eq_zero p K N data hKr hlegs hw htriv v hv)
  · intro hnt
    have hx : ∃ x, σ x ≠ x := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hnt fun x => by rw [hσ x, hall x]
    obtain ⟨x, hx⟩ := hx
    refine ⟨fun i => (if i = x then 1 else 0) - (if i = σ x then 1 else 0), ?_, ?_⟩
    · intro h0
      have := congrFun h0 x
      simp only [Pi.zero_apply, if_neg (Ne.symm hx)] at this
      norm_num at this
    · rw [flipOdd_iff p K N data hKr hlegs hw σ hσ]
      intro i
      by_cases h1 : i = x
      · subst h1
        simp [hx, Ne.symm hx]
      · by_cases h2 : i = σ x
        · subst h2
          simp [hinv, hx, Ne.symm hx]
        · have h3 : σ i ≠ x := fun e => h2 (by rw [← e, hinv])
          have h4 : σ i ≠ σ x := fun e => h1 (σ.injective e)
          simp [h1, h2, h3, h4]

end Flip

/-! ## Ogg's theorem with the Monster's primes, on the shtuka -/

/-- **Ogg's theorem on the shtuka (node).** At level 1, over an algebraically closed field `K` of characteristic `p`,
Frobenius fixes every supersingular place exactly when `p` is one of the 15 primes of `monsterPrimes`. Classically: every
supersingular `j` lies in `𝔽_p` exactly when `X₀(p)⁺` has genus 0 (Ogg), and those primes are the primes dividing the
Monster's order. On the proof path it is the shtuka's Frobenius at its own prime, read against the Monster. -/
def Ogg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K]
    (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data),
    FlipTrivial p K 1 data hKr ↔ p ∈ RH.Thesis.PackingMass.monsterPrimes

section Doors

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K]
  [Fintype ↥(ssPlaces p 1 K)] {data : ModularPolynomialData p} {hKr : KroneckerCongruence p data}
  {hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K 1 ℓ).toRingHom.IsIntegral}
  {hw : ∀ x : ↥(ssPlaces p 1 K), 0 < placeWidthChar p 1 x.1}

open Classical in
/-- **At a Monster prime the shtuka's operator at its own prime is the identity**, and it has no odd vector. -/
theorem ogg_monster (hO : Ogg) (hp : p ∈ RH.Thesis.PackingMass.monsterPrimes) :
    Tp p K 1 data hKr hlegs hw = 1 ∧
      ∀ v : ↥(ssPlaces p 1 K) → ℚ, Tp p K 1 data hKr hlegs hw *ᵥ v = -v → v = 0 := by
  have htriv := (hO p K data hKr).2 hp
  exact ⟨(Tp_eq_one_iff p K 1 data hKr hlegs hw).2 htriv,
    flipOdd_eq_zero p K 1 data hKr hlegs hw htriv⟩

/-- **Off the Monster's primes the shtuka's operator at its own prime has an odd vector**, given Frobenius as an
involution of the supersingular places. -/
theorem ogg_not_monster (hO : Ogg) (hp : p ∉ RH.Thesis.PackingMass.monsterPrimes)
    (σ : Equiv.Perm ↥(ssPlaces p 1 K)) (hσ : ∀ x, frobOnPlacesGeomLevel K 1 data hKr x.1 = (σ x).1)
    (hinv : ∀ x, σ (σ x) = x) :
    ∃ v : ↥(ssPlaces p 1 K) → ℚ, v ≠ 0 ∧ Tp p K 1 data hKr hlegs hw *ᵥ v = -v :=
  (exists_flipOdd_iff p K 1 data hKr hlegs hw σ hσ hinv).2 fun h => hp ((hO p K data hKr).1 h)

/-- **Ogg on the shtuka, both ways**: given the node and Frobenius as an involution, the shtuka's operator at its own
prime has a nonzero odd vector exactly when `p` is not a Monster prime. -/
theorem flipOdd_iff_not_monster (hO : Ogg)
    (σ : Equiv.Perm ↥(ssPlaces p 1 K)) (hσ : ∀ x, frobOnPlacesGeomLevel K 1 data hKr x.1 = (σ x).1)
    (hinv : ∀ x, σ (σ x) = x) :
    (∃ v : ↥(ssPlaces p 1 K) → ℚ, v ≠ 0 ∧ Tp p K 1 data hKr hlegs hw *ᵥ v = -v) ↔
      p ∉ RH.Thesis.PackingMass.monsterPrimes := by
  rw [exists_flipOdd_iff p K 1 data hKr hlegs hw σ hσ hinv, hO p K data hKr]

end Doors

/-! ## The Monster's order -/

/-- The order of the Monster group, as a number (the group itself is not in Mathlib). -/
def monsterOrder : ℕ := 808017424794512875886459904961710757005754368000000000

/-- `|M| = 2⁴⁶ · 3²⁰ · 5⁹ · 7⁶ · 11² · 13³ · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71`. -/
theorem monsterOrder_eq :
    monsterOrder = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71 := by
  norm_num [monsterOrder]

/-- **The primes dividing the Monster's order are `monsterPrimes`.** On the proof path: the list in `Ogg` is the
Monster's. -/
theorem primeFactors_monsterOrder : monsterOrder.primeFactors = RH.Thesis.PackingMass.monsterPrimes := by
  rw [monsterOrder_eq]
  simp only [Nat.primeFactors_mul, Nat.primeFactors_pow, ne_eq, mul_eq_zero, pow_eq_zero_iff,
    OfNat.ofNat_ne_zero, not_false_eq_true, or_self, Nat.Prime.primeFactors,
    show Nat.Prime 2 by norm_num, show Nat.Prime 3 by norm_num, show Nat.Prime 5 by norm_num,
    show Nat.Prime 7 by norm_num, show Nat.Prime 11 by norm_num, show Nat.Prime 13 by norm_num,
    show Nat.Prime 17 by norm_num, show Nat.Prime 19 by norm_num, show Nat.Prime 23 by norm_num,
    show Nat.Prime 29 by norm_num, show Nat.Prime 31 by norm_num, show Nat.Prime 41 by norm_num,
    show Nat.Prime 47 by norm_num, show Nat.Prime 59 by norm_num, show Nat.Prime 71 by norm_num]
  decide

end RH.OggShtuka
