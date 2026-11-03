import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_canonicalPicardMarker_lower_iff_all_regularized
open ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.MarkerStability
open scoped InnerProductSpace lp Classical ComplexOrder Topology
open Filter Set
set_option autoImplicit false
noncomputable section

theorem ConnesGreen.canonicalPicardMarker_lower_iff_all_regularized
    (t : ℝ) (ht : 0 < t) (S : Finset CriticalZeros) (a : ℝ) :
    a • (1 : ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ]
      ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ)) ≤ canonicalPicardMarker t ht S ↔
    ∀ ε : ℝ, 0 < ε → a • 1 ≤ canonicalRegularizedMarker t ht S ε := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_canonicalPicardMarker_lower_iff_all_regularized.solution

