import Mathlib
import Definitions.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators FourierTransform Real
open MeasureTheory Module
open SchwartzMap
variable {d : ℕ}
variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]

theorem SchwartzMap.integer_lattice_poisson_identity (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (v : (EuclideanSpace ℝ (Fin d))) :
    (∑' ℓ : L, f (v + (ℓ : (EuclideanSpace ℝ (Fin d))))) =
      (1 / ZLattice.covolume L) *
        ∑' m : polarIntegerLattice (d := d) L,
          (𝓕 (fun x : (EuclideanSpace ℝ (Fin d)) => f x) m) * Complex.exp (2 * π * Complex.I * ⟪v, m⟫_[ℝ]) := by sorry
