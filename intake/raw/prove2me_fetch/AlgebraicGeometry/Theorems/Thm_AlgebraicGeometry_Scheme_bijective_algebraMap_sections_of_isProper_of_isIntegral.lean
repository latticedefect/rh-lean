import Mathlib
import Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.bijective_algebraMap_sections_of_isProper_of_isIntegral
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k))
    [IsProper π] [IsIntegral X] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
    Function.Bijective (algebraMap k Γ(X, ⊤)) := by sorry
