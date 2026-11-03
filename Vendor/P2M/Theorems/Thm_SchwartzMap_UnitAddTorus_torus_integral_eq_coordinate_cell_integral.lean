import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SchwartzMap_UnitAddTorus_torus_integral_eq_coordinate_cell_integral
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators Real
open MeasureTheory
open SchwartzMap SchwartzMap.UnitAddTorus

theorem SchwartzMap.UnitAddTorus.torus_integral_eq_coordinate_cell_integral (n : ℕ) (t : ℝ) (g : UnitAddTorus (Fin n) → ℂ)
    (hg : AEStronglyMeasurable g (volume : Measure (UnitAddTorus (Fin n)))) :
    (∫ y : UnitAddTorus (Fin n), g y) =
      ∫ x, g (coordinateTorusProjection n x) ∂(volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi fun _ : Fin n => Set.Ioc t (t + 1)) := by p2m_exact_reverting @_root_.P2MW.S_SchwartzMap_UnitAddTorus_torus_integral_eq_coordinate_cell_integral.solution
