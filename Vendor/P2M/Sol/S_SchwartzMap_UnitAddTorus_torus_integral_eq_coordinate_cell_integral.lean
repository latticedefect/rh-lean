import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import Vendor.P2M.Theorems.Thm_SchwartzMap_UnitAddTorus_coordinate_torus_projection_measure_preserving
import Vendor.P2M.Theorems.Thm_SchwartzMap_UnitAddTorus_restricted_product_volume_eq_product_restriction
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_UnitAddTorus_torus_integral_eq_coordinate_cell_integral -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap SchwartzMap.UnitAddTorus" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators Real
open MeasureTheory
open SchwartzMap SchwartzMap.UnitAddTorus
namespace SchwartzMap.UnitAddTorus
theorem _root_.P2MW.S_SchwartzMap_UnitAddTorus_torus_integral_eq_coordinate_cell_integral.solution (n : ℕ) (t : ℝ) (g : UnitAddTorus (Fin n) → ℂ)
    (hg : AEStronglyMeasurable g (volume : Measure (UnitAddTorus (Fin n)))) :
    (∫ y : UnitAddTorus (Fin n), g y) =
      ∫ x, g (coordinateTorusProjection n x) ∂(volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi fun _ : Fin n => Set.Ioc t (t + 1)) := by
  have hmp := coordinate_torus_projection_measure_preserving n t
  have h1 :
      (∫ y : UnitAddTorus (Fin n), g y) =
        ∫ x, g (coordinateTorusProjection n x) ∂(Measure.pi fun _ : Fin n =>
          (volume : Measure ℝ).restrict (Set.Ioc t (t + 1))) := by
    rw [← hmp.map_eq]
    simpa using! (MeasureTheory.integral_map (hφ := hmp.aemeasurable) (f := g)
      (hfm := by simpa [hmp.map_eq] using! hg))
  simpa [(restricted_product_volume_eq_product_restriction n t).symm] using! h1
end SchwartzMap.UnitAddTorus
