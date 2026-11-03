import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import Vendor.P2M.Theorems.Thm_SchwartzMap_PoissonSummation_Standard_fourier_character_euclidean_projection
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_PoissonSummation_Standard_fourier_character_projection_exponential -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators FourierTransform
open MeasureTheory
open SchwartzMap SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard
variable {d : ℕ}
open UnitAddTorus
variable (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
namespace SchwartzMap.PoissonSummation.Standard
theorem _root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_fourier_character_projection_exponential.solution (n : Fin d → ℤ) (x : (EuclideanSpace ℝ (Fin d))) :
    UnitAddTorus.mFourier n (PoissonSummation.Standard.euclideanTorusProjection (d := d) x) =
      Complex.exp
        (2 * Real.pi * Complex.I *
          ⟪x, SchwartzMap.PoissonSummation.Standard.embeddedIntegerVector (d := d) n⟫_[ℝ]) := by
  have hinner :
      inner ℝ x (SchwartzMap.PoissonSummation.Standard.embeddedIntegerVector (d := d) n) =
        RCLike.wInner (𝕜 := ℝ) 1 x.ofLp
          (SchwartzMap.PoissonSummation.Standard.embeddedIntegerVector (d := d) n).ofLp :=
    RCLike.inner_eq_wInner_one x (embeddedIntegerVector n)
  simpa [Real.fourierChar_apply, mul_assoc, mul_comm, hinner] using!
    (fourier_character_euclidean_projection (d := d) (n := n) (x := x))
end SchwartzMap.PoissonSummation.Standard
