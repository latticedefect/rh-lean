import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import Vendor.P2M.Theorems.Thm_SchwartzMap_UnitAddTorus_fourier_character_coordinate_projection
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_UnitAddTorus_fourier_character_coordinate_projection_ofLp -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap SchwartzMap.UnitAddTorus" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators Real
open MeasureTheory
open SchwartzMap SchwartzMap.UnitAddTorus
namespace SchwartzMap.UnitAddTorus
theorem _root_.P2MW.S_SchwartzMap_UnitAddTorus_fourier_character_coordinate_projection_ofLp.solution (n : ℕ) (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (coordinateTorusProjection n (WithLp.ofLp x)) =
      Complex.exp
        (2 * π * Complex.I *
          (∑ i : Fin n, (k i : ℝ) * x i)) := by
  simpa using! (fourier_character_coordinate_projection (n := n) (k := k) (x := WithLp.ofLp x))
end SchwartzMap.UnitAddTorus
