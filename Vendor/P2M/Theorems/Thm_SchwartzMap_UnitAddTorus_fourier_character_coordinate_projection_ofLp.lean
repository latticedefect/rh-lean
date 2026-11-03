import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SchwartzMap_UnitAddTorus_fourier_character_coordinate_projection_ofLp
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators Real
open MeasureTheory
open SchwartzMap SchwartzMap.UnitAddTorus

theorem SchwartzMap.UnitAddTorus.fourier_character_coordinate_projection_ofLp (n : ℕ) (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (coordinateTorusProjection n (WithLp.ofLp x)) =
      Complex.exp
        (2 * π * Complex.I *
          (∑ i : Fin n, (k i : ℝ) * x i)) := by p2m_exact_reverting @_root_.P2MW.S_SchwartzMap_UnitAddTorus_fourier_character_coordinate_projection_ofLp.solution
