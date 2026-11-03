import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_UnitAddTorus_restricted_product_volume_eq_product_restriction -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap SchwartzMap.UnitAddTorus" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators Real
open MeasureTheory
open SchwartzMap SchwartzMap.UnitAddTorus
namespace SchwartzMap.UnitAddTorus
theorem _root_.P2MW.S_SchwartzMap_UnitAddTorus_restricted_product_volume_eq_product_restriction.solution (n : ℕ) (t : ℝ) :
    (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ : Fin n => Set.Ioc t (t + 1)) =
      Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc t (t + 1)) := by
  simpa using! (Measure.restrict_pi_pi
    (μ := fun _ : Fin n => (volume : Measure ℝ)) (s := fun _ : Fin n => Set.Ioc t (t + 1)))
end SchwartzMap.UnitAddTorus
