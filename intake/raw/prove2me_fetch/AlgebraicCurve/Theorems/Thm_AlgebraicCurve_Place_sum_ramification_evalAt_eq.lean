import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_CanonicalDivisor
import Definitions.Def_AlgebraicCurve_RegularDifferentials
import Definitions.Def_AlgebraicCurve_PlaceEvaluation

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve IntermediateField

theorem AlgebraicCurve.Place.sum_ramification_evalAt_eq {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [HasCanonicalDivisor (K := ℂ) (F := F)]
    {x : F} (htr : Transcendental ℂ x) [FiniteDimensional (↥(adjoin ℂ ({x} : Set F))) F]
    (B : Finset ℂ)
    (hB : ∀ (b : ℂ) (w : Place ℂ F), x ∈ w.toValuationSubring → Place.evalAt w x = b →
      (w.ord (x - algebraMap ℂ F b)).toNat ≠ 1 → b ∈ B)
    (t : ℂ → Finset (Place ℂ F))
    (ht : ∀ b ∈ B, ∀ w : Place ℂ F, w ∈ t b ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b)
    (p : Finset (Place ℂ F)) (hp : ∀ w : Place ℂ F, w ∈ p ↔ x ∉ w.toValuationSubring) :
    (∑ b ∈ B, ∑ w ∈ t b, (((w.ord (x - algebraMap ℂ F b)).toNat : ℤ) - 1)) +
        ∑ w ∈ p, (((w.ord x⁻¹).toNat : ℤ) - 1) =
      2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) - 2 +
        2 * (Module.finrank (↥(adjoin ℂ ({x} : Set F))) F : ℤ) := by sorry
