import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import Vendor.P2M.Theorems.Thm_SchwartzMap_PoissonSummation_Standard_torus_descended_periodization_comp_projection
import Vendor.P2M.Theorems.Thm_SchwartzMap_PoissonSummation_Standard_fourier_character_projection_exponential
import Vendor.P2M.Theorems.Thm_SchwartzMap_PoissonSummation_Standard_fourier_coefficient_torus_periodization
import Vendor.P2M.Theorems.Thm_SchwartzMap_PoissonSummation_Standard_summable_fourier_coefficients_torus_periodization
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_PoissonSummation_Standard_reference_lattice_poisson_formula -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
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
theorem _root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_reference_lattice_poisson_formula.solution (v : (EuclideanSpace ℝ (Fin d))) :
    (∑' ℓ : (SchwartzMap.referenceIntegerLattice d), f (v + (ℓ : (EuclideanSpace ℝ (Fin d))))) =
      ∑' n : Fin d → ℤ,
        (𝓕 (fun x : (EuclideanSpace ℝ (Fin d)) => f x) (SchwartzMap.PoissonSummation.Standard.embeddedIntegerVector (d := d) n)) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              ⟪v, SchwartzMap.PoissonSummation.Standard.embeddedIntegerVector (d := d) n⟫_[ℝ]) := by
  simpa [torus_descended_periodization_comp_projection (d := d) (f := f) v, lattice_periodized_map_apply (d := d) (f := f), smul_eq_mul,
    fourier_coefficient_torus_periodization (d := d) (f := f), fourier_character_projection_exponential (d := d), mul_assoc,
    mul_left_comm, mul_comm] using!
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
        (f := torusDescendedPeriodization (d := d) f)
        (summable_fourier_coefficients_torus_periodization (d := d) (f := f))
        (euclideanTorusProjection (d := d) v)).tsum_eq.symm
end SchwartzMap.PoissonSummation.Standard
