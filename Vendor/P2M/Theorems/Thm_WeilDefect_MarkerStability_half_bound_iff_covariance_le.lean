import Vendor.P2M.Definitions.Def_WeilMarker_regularized_cost
import P2M.Util
import Vendor.P2M.Sol.S_WeilDefect_MarkerStability_half_bound_iff_covariance_le
open scoped InnerProductSpace ComplexOrder
open WeilDefect.MarkerStability

theorem WeilDefect.MarkerStability.half_bound_iff_covariance_le {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] H) (hA : IsStrictlyPositive A) (N : K →L[ℂ] H) :
    (1 / 2 : ℝ) • (1 : K →L[ℂ] K) ≤ marker A N ↔ N ∘L N.adjoint ≤ A := by p2m_exact_reverting @_root_.P2MW.S_WeilDefect_MarkerStability_half_bound_iff_covariance_le.solution

