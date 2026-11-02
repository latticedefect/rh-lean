import Definitions.Def_AlgebraicGeometry_KwPthPowerKerDExpansionEngine

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.KwPke.kw_pke_hsep_of_isSeparable_adjoin
    {K F : Type*} [Field K] [Field F] [Algebra K F] {ℓ : ℕ} [Fact ℓ.Prime] [CharP F ℓ]
    [PerfectField K] (t : F)
    (hsepK : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F) :
    ∀ x : F, IsSeparable (kw_pke_expansionField (ℓ := ℓ) t).toSubfield x := by sorry
