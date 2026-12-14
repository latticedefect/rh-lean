import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Vendor.FLT.Definitions.Def_WeierstrassCurve_RationalEnd
import Vendor.Whole.Dec14.OggShtuka.OggShtuka

/-!
# Ogg in the rings

The shtuka's flip, read in the endomorphism rings of the supersingular curves rather than on Brandt matrices. The rings are
the FLT tree's own objects, as in its Čerednik–Drinfeld theorem:
- maximal orders `Λ : Submodule ℤ ℍ[ℚ, a, b]` (`QuaternionAlgebra.IsMaximalOrder`) of the definite algebra ramified
  exactly at `p` (`IsDefiniteRamifiedExactlyAt a b p`);
- the endomorphism ring `WeierstrassCurve.rationalEndSubring κ X` of a supersingular curve, matched with `Λ` by an
  injective ring map `θ` with range `Λ`.

* `ContainsSqrtNeg Λ p`: `Λ` has an element `x` with `x² = −p`. In `ℍ[ℚ, a, b]` that is a trace-zero element of reduced
  norm `p` (`mul_self_eq_neg_natCast_iff`, `containsSqrtNeg_iff`).
* Through `θ`, the curve's endomorphism ring contains a square root of `−p` exactly when `Λ` does
  (`endHasSqrtNeg_iff_containsSqrtNeg`).
* Two classical inputs are nodes:
  - `DeuringFrobenius`: a supersingular curve has `j^p = j` exactly when its endomorphism ring contains a square root of
    `−p`, its Frobenius;
  - `OggRings`: every maximal order of the definite algebra ramified at `p` contains a square root of `−p` exactly when
    `p ∈ monsterPrimes`.
* The doors:
  - a curve matched with a maximal order has `j ∈ 𝔽_p` exactly when the order contains `√−p` (`j_frob_iff_containsSqrtNeg`);
  - at a Monster prime every such curve has `j ∈ 𝔽_p` (`ogg_rings_curve`), and off them some order lacks `√−p`
    (`ogg_rings_not_monster`);
  - the shtuka's flip is trivial exactly when every ring contains `√−p` (`flipTrivial_iff_rings`).
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra ModularCurve CerednikDrinfeld

namespace RH.OggShtuka

/-! ## A square root of `−p` in an order -/

/-- The order `Λ` contains a square root of `−p`. -/
def ContainsSqrtNeg {a b : ℚ} (Λ : Submodule ℤ ℍ[ℚ, a, b]) (p : ℕ) : Prop :=
  ∃ x ∈ Λ, x * x = -(p : ℍ[ℚ, a, b])

/-- **A square root of `−p` is a trace-zero element of reduced norm `p`.** In `ℍ[ℚ, a, b]`, for `p > 0`,
`x² = −p` exactly when `re x = 0` and `(x x̄).re = p`. On the proof path: it is the condition the receipt tests on the
trace-zero part of each ring. -/
theorem mul_self_eq_neg_natCast_iff {a b : ℚ} {p : ℕ} (hp : 0 < p) (x : ℍ[ℚ, a, b]) :
    x * x = -(p : ℍ[ℚ, a, b]) ↔ x.re = 0 ∧ (x * star x).re = p := by
  have hre : ∀ y : ℍ[ℚ, a, b], (y * y).re =
      y.re * y.re + a * y.imI * y.imI + b * y.imJ * y.imJ - a * b * y.imK * y.imK := by
    intro y; simp only [QuaternionAlgebra.re_mul]; ring
  have hI : ∀ y : ℍ[ℚ, a, b], (y * y).imI = 2 * y.re * y.imI := by
    intro y; simp only [QuaternionAlgebra.imI_mul]; ring
  have hJ : ∀ y : ℍ[ℚ, a, b], (y * y).imJ = 2 * y.re * y.imJ := by
    intro y; simp only [QuaternionAlgebra.imJ_mul]; ring
  have hK : ∀ y : ℍ[ℚ, a, b], (y * y).imK = 2 * y.re * y.imK := by
    intro y; simp only [QuaternionAlgebra.imK_mul]; ring
  have hN : (x * star x).re =
      x.re * x.re - a * x.imI * x.imI - b * x.imJ * x.imJ + a * b * x.imK * x.imK := by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]; ring
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  constructor
  · intro h
    have e0 := congrArg QuaternionAlgebra.re h
    have e1 := congrArg QuaternionAlgebra.imI h
    have e2 := congrArg QuaternionAlgebra.imJ h
    have e3 := congrArg QuaternionAlgebra.imK h
    rw [hre] at e0; rw [hI] at e1; rw [hJ] at e2; rw [hK] at e3
    simp at e0 e1 e2 e3
    have hr : x.re = 0 := by
      by_contra hr
      have i0 : x.imI = 0 := by rcases e1 with h | h <;> simp_all
      have j0 : x.imJ = 0 := by rcases e2 with h | h <;> simp_all
      have k0 : x.imK = 0 := by rcases e3 with h | h <;> simp_all
      rw [i0, j0, k0] at e0
      nlinarith [mul_self_nonneg x.re]
    refine ⟨hr, ?_⟩
    rw [hN, hr]; rw [hr] at e0; linarith
  · rintro ⟨hr, hn⟩
    ext
    · rw [hre]; rw [hN, hr] at hn; simp [hr]; linarith
    · rw [hI, hr]; simp
    · rw [hJ, hr]; simp
    · rw [hK, hr]; simp

/-- `Λ` contains a square root of `−p` exactly when it has a trace-zero element of reduced norm `p`. -/
theorem containsSqrtNeg_iff {a b : ℚ} {p : ℕ} (hp : 0 < p) (Λ : Submodule ℤ ℍ[ℚ, a, b]) :
    ContainsSqrtNeg Λ p ↔ ∃ x ∈ Λ, x.re = 0 ∧ (x * star x).re = p :=
  exists_congr fun x => and_congr_right fun _ => mul_self_eq_neg_natCast_iff hp x

/-! ## The endomorphism ring of a supersingular curve -/

section Curve

variable (κ : Type) [Field κ] [DecidableEq κ]

/-- The endomorphism ring of `X` contains a square root of `−p`. -/
def EndHasSqrtNeg (X : WeierstrassCurve κ) (p : ℕ) : Prop :=
  ∃ φ : ↥(WeierstrassCurve.rationalEndSubring κ X), φ * φ = -(p : ↥(WeierstrassCurve.rationalEndSubring κ X))

/-- **The endomorphism ring and the order agree.** If `θ` is an injective ring map from the endomorphism ring of `X`
onto `Λ` (as in the Čerednik–Drinfeld theorem), the endomorphism ring contains a square root of `−p` exactly when `Λ`
does. -/
theorem endHasSqrtNeg_iff_containsSqrtNeg {a b : ℚ} (X : WeierstrassCurve κ) (p : ℕ)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b])) :
    EndHasSqrtNeg κ X p ↔ ContainsSqrtNeg Λ p := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨θ φ, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hθΛ]; exact ⟨φ, rfl⟩
    · rw [← map_mul, hφ, map_neg, map_natCast]
  · rintro ⟨x, hx, hxx⟩
    rw [← SetLike.mem_coe, ← hθΛ] at hx
    obtain ⟨φ, rfl⟩ := hx
    refine ⟨φ, hθ ?_⟩
    rw [map_mul, hxx, map_neg, map_natCast]

end Curve

/-! ## The classical inputs, as nodes -/

/-- **Deuring's Frobenius criterion (node).** Over an algebraically closed field of characteristic `p`, a supersingular
curve `X` has `j(X)^p = j(X)` exactly when its endomorphism ring contains a square root of `−p`. Classically: over `𝔽_p`
the Frobenius has trace 0 and degree `p`; conversely an endomorphism of degree `p` of a supersingular curve factors
through Frobenius, so `X ≅ X^{(p)}`. On the proof path it turns the shtuka's flip into a statement about the rings. -/
def DeuringFrobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p] [DecidableEq κ]
    (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) →
      (X.j ^ p = X.j ↔ EndHasSqrtNeg κ X p)

/-- **Ogg in the rings (node).** For the definite quaternion algebra ramified exactly at `p`, every maximal order
contains a square root of `−p` exactly when `p` is one of the 15 primes of `monsterPrimes`. On the proof path it is the
shtuka's trivial flip read in the endomorphism rings. -/
def OggRings : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ℚ), IsDefiniteRamifiedExactlyAt a b p →
    ((∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → ContainsSqrtNeg Λ p) ↔
      p ∈ RH.Thesis.PackingMass.monsterPrimes)

/-! ## The doors -/

section Doors

variable {p : ℕ} [Fact p.Prime] {a b : ℚ}

/-- **A curve's `j` is in `𝔽_p` exactly when its ring contains `√−p`.** With Deuring's criterion and `θ` matching the
endomorphism ring of a supersingular `X` with `Λ`. -/
theorem j_frob_iff_containsSqrtNeg (hD : DeuringFrobenius) {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    [DecidableEq κ] (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b])) :
    X.j ^ p = X.j ↔ ContainsSqrtNeg Λ p :=
  (hD p κ X hss).trans (endHasSqrtNeg_iff_containsSqrtNeg κ X p Λ θ hθ hθΛ)

/-- **At a Monster prime every maximal order contains `√−p`.** -/
theorem ogg_rings_monster (hO : OggRings) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (hp : p ∈ RH.Thesis.PackingMass.monsterPrimes) {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsMaximalOrder Λ) :
    ContainsSqrtNeg Λ p :=
  (hO p a b hdef).2 hp Λ hΛ

/-- **Off the Monster's primes some maximal order lacks `√−p`.** -/
theorem ogg_rings_not_monster (hO : OggRings) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (hp : p ∉ RH.Thesis.PackingMass.monsterPrimes) :
    ∃ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ ∧ ¬ ContainsSqrtNeg Λ p := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  exact hp ((hO p a b hdef).1 h)

/-- **At a Monster prime every supersingular curve matched with a maximal order has `j ∈ 𝔽_p`.** With both nodes, `θ`
matching the endomorphism ring of `X` with a maximal order `Λ` of the definite algebra ramified at `p`. On the proof path:
the shtuka's flip is trivial at the Monster primes, from the rings. -/
theorem ogg_rings_curve (hO : OggRings) (hD : DeuringFrobenius) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (hp : p ∈ RH.Thesis.PackingMass.monsterPrimes) {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    [DecidableEq κ] (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0)
    {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsMaximalOrder Λ)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b])) :
    X.j ^ p = X.j :=
  (j_frob_iff_containsSqrtNeg hD X hss Λ θ hθ hθΛ).2 (ogg_rings_monster hO hdef hp hΛ)

/-- **The shtuka's flip and the rings.** With Ogg on the shtuka (`Ogg`) and in the rings (`OggRings`): Frobenius fixes
every supersingular place at level 1 exactly when every maximal order of the definite algebra ramified at `p` contains a
square root of `−p`. On the proof path: the two readings of the shtuka at its own prime, the genus and the rings, are the
same condition. -/
theorem flipTrivial_iff_rings (hO : Ogg) (hR : OggRings) (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    [DecidableEq K] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hdef : IsDefiniteRamifiedExactlyAt a b p) :
    FlipTrivial p K 1 data hKr ↔ ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → ContainsSqrtNeg Λ p :=
  (hO p K data hKr).trans (hR p a b hdef).symm

end Doors

end RH.OggShtuka
