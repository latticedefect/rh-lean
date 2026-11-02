import Mathlib
import Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_CanonicalDivisor

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_genus_complex (F : Type*) [Field F]
    [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧ FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] [HasCanonicalDivisor (K := ℂ) (F := F)]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (Pic0.torsion ℂ F p) = p ^ (2 * genus ℂ F) := by sorry
