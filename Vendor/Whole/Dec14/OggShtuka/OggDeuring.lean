import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Vendor.Whole.Dec14.OggShtuka.OggRings

/-!
# The Deuring door: Ogg in the rings from Ogg on the curves

`RH.OggShtuka.OggRings` (every maximal order of the definite algebra ramified at `p` contains a square root of `−p`
exactly at the Monster primes) is not an input of its own: it follows from Ogg on the curves through Deuring.

The inputs:
* `OggCurves` (node): over the algebraic closure of `𝔽_p`, every supersingular curve has `j^p = j` exactly when
  `p ∈ monsterPrimes`. This is Ogg's theorem in its classical form.
* `DeuringFrobenius` (node, `OggRings.lean`): `j^p = j` exactly when the endomorphism ring contains `√−p`.
* The record's Deuring statement `RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`:
  every maximal order is the endomorphism ring of a supersingular curve. The FLT tree proves it; the record imports the
  statement.
* `DeuringEnd` (node): every supersingular curve's endomorphism ring is a maximal order of the definite algebra ramified
  at `p`, the other half of Deuring.

The doors:
* at a Monster prime every maximal order contains `√−p` (`containsSqrtNeg_of_monster`), which needs only the first three;
* if every maximal order contains `√−p`, `p` is a Monster prime (`monster_of_containsSqrtNeg`), which needs `DeuringEnd`;
* together they give `OggRings` (`oggRings_of_deuring`);
* the Frobenius twist of a curve has `j` raised to the `p` (`j_frobeniusTwist`). That is the twist that the FLT tree's
  `ModularCurve.frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius` puts on the shtuka's places.
-/

set_option autoImplicit false

open scoped Quaternion
open QuaternionAlgebra

namespace RH.OggShtuka

/-- The record's Deuring statement: every maximal order of the definite algebra ramified at `p` is the endomorphism
ring of a supersingular curve over any algebraically closed field algebraic over `𝔽_p`. -/
abbrev DeuringEvery : Prop :=
  RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-- **Deuring, the other half (node).** Over an algebraically closed field algebraic over `𝔽_p`, the endomorphism ring of
every supersingular curve is matched, by an injective ring map onto it, with a maximal order of the definite algebra
ramified exactly at `p`. On the proof path: it sends a condition on all maximal orders to every supersingular curve. -/
def DeuringEnd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p]
    [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] (a b : ℚ), IsDefiniteRamifiedExactlyAt a b p →
    ∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) →
      ∃ (Λ : Submodule ℤ ℍ[ℚ, a, b]) (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b]),
        IsMaximalOrder Λ ∧ Function.Injective θ ∧ Set.range θ = (Λ : Set ℍ[ℚ, a, b])

/-- **Ogg on the curves (node).** Over an algebraically closed field algebraic over `𝔽_p`, every supersingular curve has
`j^p = j` exactly when `p ∈ monsterPrimes`. Classically (Ogg): every supersingular `j` lies in `𝔽_p` exactly when
`genus X₀(p)⁺ = 0`, and those are the primes dividing the Monster's order. On the proof path it is the shtuka's flip read
on the curves. -/
def OggCurves : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p]
    [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ],
    (∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) → X.j ^ p = X.j) ↔
      p ∈ RH.Thesis.PackingMass.monsterPrimes

/-- **The Frobenius twist raises `j` to the `p`.** On the proof path: Frobenius on the shtuka's places sends the place of
a curve to the place of its twist (the FLT tree's `frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius`),
so a place is fixed when `j^p = j`. -/
theorem j_frobeniusTwist (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (W : WeierstrassCurve K)
    [W.IsElliptic] : (W.map (frobenius K p)).j = W.j ^ p := by
  rw [WeierstrassCurve.map_j]
  rfl

section Doors

variable {p : ℕ} [Fact p.Prime] {a b : ℚ}

/-- **At a Monster prime every maximal order contains `√−p`.** From Ogg on the curves, Deuring's Frobenius criterion
and the record's Deuring statement: the order is the ring of a supersingular curve, whose `j` is in `𝔽_p`. -/
theorem containsSqrtNeg_of_monster (hC : OggCurves) (hF : DeuringFrobenius) (hD : DeuringEvery)
    (hdef : IsDefiniteRamifiedExactlyAt a b p) (hp : p ∈ RH.Thesis.PackingMass.monsterPrimes)
    {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsMaximalOrder Λ) : ContainsSqrtNeg Λ p := by
  classical
  obtain ⟨X, hX, hss, θ, hθ, hθΛ⟩ := hD (κ := AlgebraicClosure (ZMod p)) p a b hdef Λ hΛ
  have hj : X.j ^ p = X.j := (hC p (AlgebraicClosure (ZMod p))).2 hp X hss
  exact (j_frob_iff_containsSqrtNeg hF X hss Λ θ hθ hθΛ).1 hj

/-- **If every maximal order contains `√−p`, `p` is a Monster prime.** From Ogg on the curves, Deuring's Frobenius
criterion and the other half of Deuring: every supersingular curve's ring is a maximal order, so its `j` is in `𝔽_p`. -/
theorem monster_of_containsSqrtNeg (hC : OggCurves) (hF : DeuringFrobenius) (hE : DeuringEnd)
    (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (h : ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → ContainsSqrtNeg Λ p) :
    p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  classical
  refine (hC p (AlgebraicClosure (ZMod p))).1 fun X _ hss => ?_
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := hE p (AlgebraicClosure (ZMod p)) a b hdef X hss
  exact (j_frob_iff_containsSqrtNeg hF X hss Λ θ hθ hθΛ).2 (h Λ hΛ)

end Doors

/-- **The Deuring door: Ogg in the rings from Ogg on the curves.** `OggRings` follows from `OggCurves`, Deuring's
Frobenius criterion, the record's Deuring statement and the other half of Deuring. On the proof path: the rings' reading
of the shtuka's flip is the curves' reading, through Deuring. -/
theorem oggRings_of_deuring (hC : OggCurves) (hF : DeuringFrobenius) (hD : DeuringEvery) (hE : DeuringEnd) :
    OggRings := fun _ _ _ _ hdef =>
  ⟨monster_of_containsSqrtNeg hC hF hE hdef,
    fun hp _ hΛ => containsSqrtNeg_of_monster hC hF hD hdef hp hΛ⟩

end RH.OggShtuka
