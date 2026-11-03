import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_covariance_le_iff_original_tests
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
open Filter Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

theorem ConnesGreen.covariance_le_iff_original_tests (t : ℝ) (ht : 0 < t)
    (A : Physical t →L[ℂ] Physical t) (hA : IsSelfAdjoint A)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : K →L[ℂ] Physical t) :
    N ∘L N.adjoint ≤ A ↔ ∀ g : ℝ → ℂ, SupportedTest t g →
      ‖N.adjoint (sourceEmbed t (problemOneL g))‖ ^ 2 ≤
        RCLike.re ⟪A (sourceEmbed t (problemOneL g)), sourceEmbed t (problemOneL g)⟫_ℂ := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_covariance_le_iff_original_tests.solution

