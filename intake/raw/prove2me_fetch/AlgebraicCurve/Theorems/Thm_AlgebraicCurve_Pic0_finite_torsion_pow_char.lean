import Mathlib
import Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_CanonicalDivisor

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.Pic0.finite_torsion_pow_char (K F : Type*) [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F
      ∧ Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F)
    [AlgebraicCurve.IsCurveOver K F] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)] (k : ℕ) :
    Finite (AlgebraicCurve.Pic0.torsion K F (p ^ k)) := by sorry
