import Mathlib
import Definitions.Def_AlgebraicCurve_Correspondence
import Definitions.Def_AlgebraicCurve_IsCurveOver

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.isPrincipal_aeval_pushforwardAlong_torsion_of_natCard_fixedPoints_restrictAlong_eq
    (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
    (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (P : Polynomial ℤ) (hP : P.Monic)
    (hcount : ∀ n : ℕ, 0 < n →
      (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφi)^[n]).Finite ∧
        (Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφi)^[n]) : ℂ) =
          (Nat.card k : ℂ) ^ n + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ n)).sum))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (m : ℕ)
    (D : AlgebraicCurve.Divisor K F) (hD : AlgebraicCurve.Divisor.degree D = 0)
    (hDℓ : AlgebraicCurve.Divisor.IsPrincipal (((ℓ ^ m : ℕ) : ℤ) • D)) :
    AlgebraicCurve.Divisor.IsPrincipal
      (Polynomial.aeval (AlgebraicCurve.Divisor.pushforwardAlong φ hφi).toIntLinearMap P D) := by sorry
