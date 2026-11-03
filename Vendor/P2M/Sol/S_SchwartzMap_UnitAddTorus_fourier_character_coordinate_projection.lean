import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_UnitAddTorus_fourier_character_coordinate_projection -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap SchwartzMap.UnitAddTorus" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators Real
open MeasureTheory
open SchwartzMap SchwartzMap.UnitAddTorus
namespace SchwartzMap.UnitAddTorus
theorem _root_.P2MW.S_SchwartzMap_UnitAddTorus_fourier_character_coordinate_projection.solution (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier k (coordinateTorusProjection n x) =
      Complex.exp
        (2 * π * Complex.I *
          (∑ i : Fin n, (k i : ℝ) * x i)) := by
  simpa [UnitAddTorus.mFourier, ContinuousMap.coe_mk, coordinateTorusProjection, fourier_coe_apply, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm] using!
    (Complex.exp_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => 2 * π * Complex.I * ((k i : ℝ) * x i))).symm
end SchwartzMap.UnitAddTorus
