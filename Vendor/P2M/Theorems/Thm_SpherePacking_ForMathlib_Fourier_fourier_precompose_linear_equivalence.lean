import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util
import Vendor.P2M.Sol.S_SpherePacking_ForMathlib_Fourier_fourier_precompose_linear_equivalence
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open SpherePacking SpherePacking.ForMathlib SpherePacking.ForMathlib.Fourier
open scoped FourierTransform
open MeasureTheory
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem SpherePacking.ForMathlib.Fourier.fourier_precompose_linear_equivalence (A : V ≃ₗ[ℝ] V) (f : V → ℂ) (w : V) :
    𝓕 (fun x ↦ f (A x)) w =
      (abs (LinearMap.det (A : V →ₗ[ℝ] V)))⁻¹ •
        𝓕 f (((A.symm : V ≃ₗ[ℝ] V).toLinearMap).adjoint w) := by p2m_exact_reverting @_root_.P2MW.S_SpherePacking_ForMathlib_Fourier_fourier_precompose_linear_equivalence.solution
