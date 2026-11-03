import Vendor.P2M.Definitions.Def_WeilMarker_regularized_cost
import P2M.Util
import Vendor.P2M.Sol.S_WeilDefect_MarkerStability_marker_lower_iff_cost_upper
open scoped InnerProductSpace ComplexOrder
open WeilDefect.MarkerStability

theorem WeilDefect.MarkerStability.marker_lower_iff_cost_upper {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsStrictlyPositive A)
    (N : K →L[ℂ] H) (β : ℝ) (hβ : 0 < β) :
    β • (1 : K →L[ℂ] K) ≤ marker A N ↔
      selectedCost A N ≤ (β⁻¹ - 1) • (1 : K →L[ℂ] K) := by p2m_exact_reverting @_root_.P2MW.S_WeilDefect_MarkerStability_marker_lower_iff_cost_upper.solution

