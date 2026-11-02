import Mathlib
import Definitions.Def_AlgebraicGeometry_RelEffCartierDiv
import Definitions.Def_AlgebraicGeometry_IdealSheafModule
import Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
import Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.Def_AlgebraicGeometry_TwoChartCechSectionsOf

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.eulerChar_tensor_lineBundle_eq
    {k : Type u} [Field k] {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
    (x : Spec (CommRingCat.of k) ⟶ S) {r : ℕ} (D : RelEffCartierDiv f r x)
    (L : (pullback f x).Modules) (hL : Scheme.Modules.IsInvertible L)
    (𝒱 : (pullback f x).TwoAffineOpenCover) :
    (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H1
      = (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H1 + r := by sorry
