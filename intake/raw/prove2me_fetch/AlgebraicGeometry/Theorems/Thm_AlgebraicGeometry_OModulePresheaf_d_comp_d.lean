import Mathlib.AlgebraicGeometry.AffineScheme
import Definitions.Def_AlgebraicGeometry_OrderedAffineCoverCech

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

theorem AlgebraicGeometry.OModulePresheaf.d_comp_d {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π) (K : V.OrderedAffineCover) (i : ℕ) : F.d K (i + 1) ∘ₗ F.d K i = 0 := by sorry
