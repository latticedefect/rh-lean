import Mathlib
import Definitions.Def_ModularCurve_QExpFrobeniusModL
import Definitions.Def_AlgebraicCurve_Repartitions

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
    (K : Type*) [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (hF : ∃ x : ModularCurve.qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (ModularCurve.qExpFunctionFieldC K Γ)))
        (ModularCurve.qExpFunctionFieldC K Γ)) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      P.natDegree = 2 * AlgebraicCurve.genusFF K (ModularCurve.qExpFunctionFieldC K Γ) ∧
      P.coeff 0 = (p : ℤ) ^ AlgebraicCurve.genusFF K (ModularCurve.qExpFunctionFieldC K Γ) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ (m : ℕ)
        (z : AlgebraicCurve.Pic0 K (ModularCurve.qExpFunctionFieldC K Γ)),
        z ∈ AlgebraicCurve.Pic0.torsion K (ModularCurve.qExpFunctionFieldC K Γ) (ℓ ^ m) →
        Polynomial.aeval (ModularCurve.qExpFrobeniusPushforwardModL K Γ p).toIntLinearMap P z = 0) ∧
      ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt (p : ℝ) := by sorry
