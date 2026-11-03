import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_PoissonSummation_Standard_negative_character_invariant_under_lattice_shift -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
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
theorem _root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_negative_character_invariant_under_lattice_shift.solution (n : Fin d → ℤ)
    (ℓ : (SchwartzMap.referenceIntegerLattice d)) (x : (EuclideanSpace ℝ (Fin d))) :
    UnitAddTorus.mFourier (-n) (PoissonSummation.Standard.euclideanTorusProjection (d := d) (x + (ℓ : (EuclideanSpace ℝ (Fin d))))) =
      UnitAddTorus.mFourier (-n) (PoissonSummation.Standard.euclideanTorusProjection (d := d) x) := by
  rcases
      PoissonSummation.Standard.reference_lattice_element_eq_integer_vector (d := d) (x := (ℓ : (EuclideanSpace ℝ (Fin d))))
        ℓ.property with ⟨m, hm⟩
  simp [hm]
end SchwartzMap.PoissonSummation.Standard
