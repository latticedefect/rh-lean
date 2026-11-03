import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import Vendor.P2M.Theorems.Thm_SchwartzMap_integer_lattice_poisson_identity
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_latticePoissonSummationFormula -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {d : ℕ} [Fact (0 < d)]
variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
noncomputable section
open scoped BigOperators FourierTransform
open SchwartzMap
omit [Fact (0 < d)]
namespace SchwartzMap
theorem _root_.P2MW.S_SchwartzMap_latticePoissonSummationFormula.solution (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
  (v : EuclideanSpace ℝ (Fin d)) : ∑' ℓ : Λ, f (v + ℓ) = (1 / ZLattice.covolume Λ) *
  ∑' m : polarIntegerLattice (d := d) Λ, (𝓕 ⇑f m) *
    Complex.exp (2 * Real.pi * Complex.I * ⟪v, m⟫_[ℝ]) := by
  simpa using! (SchwartzMap.integer_lattice_poisson_identity (d := d) (L := Λ) f v)
end SchwartzMap
