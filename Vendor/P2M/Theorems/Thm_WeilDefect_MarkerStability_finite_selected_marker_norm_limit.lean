import Vendor.P2M.Definitions.Def_WeilMarker_regularized_cost
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import P2M.Util
import Vendor.P2M.Sol.S_WeilDefect_MarkerStability_finite_selected_marker_norm_limit
open scoped InnerProductSpace ComplexOrder Topology
open Filter Set WeilDefect.MarkerStability

theorem WeilDefect.MarkerStability.finite_selected_marker_norm_limit {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [FiniteDimensional ℂ K]
    (L : H →L[ℂ] H) (hL : 0 ≤ L) (N : K →L[ℂ] H) :
    ∃ G₀ : K →L[ℂ] K, 0 ≤ G₀ ∧ G₀ ≤ 1 ∧
      IsGLB ((fun ε : ℝ => marker (L + ε • 1) N) '' Ioi 0) G₀ ∧
      Tendsto (fun ε : ℝ => marker (L + ε • 1) N)
        (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds G₀) := by p2m_exact_reverting @_root_.P2MW.S_WeilDefect_MarkerStability_finite_selected_marker_norm_limit.solution

