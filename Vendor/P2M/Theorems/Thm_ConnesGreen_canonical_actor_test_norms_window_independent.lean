import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_canonical_actor_test_norms_window_independent
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
open Filter Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

theorem ConnesGreen.canonical_actor_test_norms_window_independent (t T : ℝ) (ht : 0 < t)
    (hT : 0 < T) (S : Finset CriticalZeros) (g : ℝ → ℂ)
    (hg : SupportedTest t g) (hgT : SupportedTest T g) :
    ‖(canonicalPositiveSynthesis T hT).adjoint (sourceEmbed T (problemOneL g))‖ ^ 2 =
      ‖(canonicalPositiveSynthesis t ht).adjoint (sourceEmbed t (problemOneL g))‖ ^ 2 ∧
    ‖(canonicalSelectedSynthesis T hT S).adjoint (sourceEmbed T (problemOneL g))‖ ^ 2 =
      ‖(canonicalSelectedSynthesis t ht S).adjoint (sourceEmbed t (problemOneL g))‖ ^ 2 := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_canonical_actor_test_norms_window_independent.solution

