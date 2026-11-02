import Definitions.Def_AlgebraicGeometry_OrderedAffineCoverCech
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Noetherian.Basic

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isIntegral_of_ih
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ]
    [IsIntegral Z] (K : Z.OrderedAffineCover)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : TopologicalSpace.Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (OModulePresheaf.unit πZ).CechFinite K := by sorry
