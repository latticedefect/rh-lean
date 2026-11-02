import Mathlib
import Definitions.Def_AlgebraicCurve_DivisorClassGroup

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.Pic0.exists_injective_addMonoidHom_torsion_dlog
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (t : F) (ht : Transcendental K t) [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    (hsepK : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F)
    (hdt : KaehlerDifferential.D K F t ≠ 0) :
    ∃ φ : AlgebraicCurve.Pic0.torsion K F p →+ Ω[F⁄K], Function.Injective φ ∧
      ∀ c, ∃ f : F, f ≠ 0 ∧ (∀ v : AlgebraicCurve.Place K F, (p : ℤ) ∣ v.ord f) ∧
        φ c = f⁻¹ • KaehlerDifferential.D K F f := by sorry
