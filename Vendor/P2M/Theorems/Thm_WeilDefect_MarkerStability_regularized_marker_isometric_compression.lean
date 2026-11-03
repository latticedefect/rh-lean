import Vendor.P2M.Definitions.Def_WeilMarker_regularized_cost
import P2M.Util
import Vendor.P2M.Sol.S_WeilDefect_MarkerStability_regularized_marker_isometric_compression
open scoped InnerProductSpace ComplexOrder Topology
open ContinuousLinearMap WeilDefect.MarkerStability

theorem WeilDefect.MarkerStability.regularized_marker_isometric_compression {H K J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (U : H →ₗᵢ[ℂ] K) (P : Q →L[ℂ] K) (N : J →L[ℂ] K)
    (ε : ℝ) (hε : 0 < ε) :
    marker (P ∘L P.adjoint + ε • 1) N ≤
      marker ((U.toContinuousLinearMap.adjoint ∘L P) ∘L
        (U.toContinuousLinearMap.adjoint ∘L P).adjoint + ε • 1)
        (U.toContinuousLinearMap.adjoint ∘L N) := by p2m_exact_reverting @_root_.P2MW.S_WeilDefect_MarkerStability_regularized_marker_isometric_compression.solution

