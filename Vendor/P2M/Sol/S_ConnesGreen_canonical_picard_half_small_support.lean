import Vendor.P2M.Theorems.Thm_ConnesGreen_canonical_selected_covariance_le_small_support
import Vendor.P2M.Theorems.Thm_ConnesGreen_RG0Integration_original_picard_half_iff_covariance
import Vendor.P2M.Definitions.Def_ConnesGreen_small_support_constants
import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesGreen_canonical_picard_half_small_support -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
theorem solution (T : ℝ) (hT : 0 < T)
    (hTr : T ≤ positiveSupportRadius) (S : Finset CriticalZeros) :
    (1 / 2 : ℝ) • (1 : ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ) →L[ℂ]
      ℓ²({ρ : CriticalZeros // ρ ∈ S}, ℂ)) ≤ canonicalPicardMarker T hT S  :=
  (ConnesGreen.RG0Integration.original_picard_half_iff_covariance T hT S).mpr
    (ConnesGreen.canonical_selected_covariance_le_small_support T hT hTr S)

