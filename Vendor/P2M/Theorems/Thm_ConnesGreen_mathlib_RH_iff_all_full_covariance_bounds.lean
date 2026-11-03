import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_actors
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_mathlib_RH_iff_all_full_covariance_bounds
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

theorem ConnesGreen.mathlib_RH_iff_all_full_covariance_bounds :
    RiemannHypothesis ↔ ∀ t : ℝ, ∀ ht : 0 < t,
      canonicalNegativeSynthesis t ht ∘L (canonicalNegativeSynthesis t ht).adjoint ≤
        canonicalPositiveCovariance t ht := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_mathlib_RH_iff_all_full_covariance_bounds.solution

