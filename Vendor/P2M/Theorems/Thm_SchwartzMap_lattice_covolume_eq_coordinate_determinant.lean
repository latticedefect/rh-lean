import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SchwartzMap_lattice_covolume_eq_coordinate_determinant
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators FourierTransform Real
open MeasureTheory Module
open SchwartzMap
variable {d : ℕ}
variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]

theorem SchwartzMap.lattice_covolume_eq_coordinate_determinant :
    ZLattice.covolume L =
      abs ((LinearMap.det : ((EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d))) →* ℝ) ((latticeCoordinateEquiv L).toLinearMap)) := by p2m_exact_reverting @_root_.P2MW.S_SchwartzMap_lattice_covolume_eq_coordinate_determinant.solution
