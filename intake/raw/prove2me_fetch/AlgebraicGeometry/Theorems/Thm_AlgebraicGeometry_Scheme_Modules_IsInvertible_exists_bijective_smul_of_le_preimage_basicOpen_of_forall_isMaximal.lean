import Mathlib
import Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
import Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] [IsJacobsonRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (hO : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)) ⊤
      Function.Bijective (algebraMap 𝔭.asIdeal.ResidueField
        Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField), ⊤)))
    (L : Y.Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal →
      Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField))).obj L ≅
        SheafOfModules.unit
          (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField)).ringCatSheaf))
    (𝔭 : PrimeSpectrum R) :
    ∃ (g : R) (m : Γ(L, ⊤)), g ∉ 𝔭.asIdeal ∧ ∀ V : Y.Opens, V ≤ f ⁻¹ᵁ (PrimeSpectrum.basicOpen g) →
      Function.Bijective fun a : Γ(Y, V) =>
        a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(L, V)) := by sorry
