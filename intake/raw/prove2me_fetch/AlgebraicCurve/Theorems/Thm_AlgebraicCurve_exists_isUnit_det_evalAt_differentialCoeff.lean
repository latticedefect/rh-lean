import Mathlib
import Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_CanonicalDivisor
import Definitions.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.Def_AlgebraicCurve_RegularDifferentials

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.exists_isUnit_det_evalAt_differentialCoeff
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    {n : ℕ} (b : Module.Basis (Fin n) K ↥(regularDifferentials K F)) :
    ∃ v : Fin n → Place K F, Function.Injective v ∧
      IsUnit (Matrix.det (Matrix.of fun i j : Fin n =>
        (v j).evalAt ((v j).differentialCoeff (b i : Ω[F⁄K])))) ∧
      ∀ f : F,
        (∀ w : Place K F, -((∑ j, Finsupp.single (v j) (1 : ℤ) : Divisor K F) w) ≤ w.ord f) →
          ∃ c : K, f = algebraMap K F c := by sorry
