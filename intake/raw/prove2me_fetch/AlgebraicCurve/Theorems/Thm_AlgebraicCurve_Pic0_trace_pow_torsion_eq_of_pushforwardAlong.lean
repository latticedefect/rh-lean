import Mathlib
import Definitions.Def_AlgebraicCurve_Correspondence
import Definitions.Def_AlgebraicCurve_IsCurveOver

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.Pic0.trace_pow_torsion_eq_of_pushforwardAlong
    (k K F₀ F : Type*) [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F₀] [Field F]
    [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
    (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (m : ℕ) (hm : 0 < m)
    (T : AlgebraicCurve.Pic0.torsion K F (ℓ ^ m) →ₗ[ZMod (ℓ ^ m)]
      AlgebraicCurve.Pic0.torsion K F (ℓ ^ m))
    (hT : ∀ (D : AlgebraicCurve.Divisor.degZero (K := K) (F := F))
      (hD : AlgebraicCurve.Pic0.mk D ∈ AlgebraicCurve.Pic0.torsion K F (ℓ ^ m)),
      ((T ⟨AlgebraicCurve.Pic0.mk D, hD⟩ : AlgebraicCurve.Pic0.torsion K F (ℓ ^ m)) :
          AlgebraicCurve.Pic0 K F) =
        AlgebraicCurve.Pic0.mk ⟨AlgebraicCurve.Divisor.pushforwardAlong φ hφi D,
          AlgebraicCurve.Divisor.pushforwardAlong_mem_degZero φ hφi D.2⟩)
    (n : ℕ) (hn : 0 < n) :
    LinearMap.trace (ZMod (ℓ ^ m)) (AlgebraicCurve.Pic0.torsion K F (ℓ ^ m)) (T ^ n) =
      (Nat.card k : ZMod (ℓ ^ m)) ^ n + 1 -
        (Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφi)^[n]) :
          ZMod (ℓ ^ m)) := by sorry
