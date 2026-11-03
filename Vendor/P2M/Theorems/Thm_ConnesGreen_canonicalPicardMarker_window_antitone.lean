import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_canonicalPicardMarker_window_antitone
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open WeilDefect.MarkerStability
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
open Filter Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

theorem ConnesGreen.canonicalPicardMarker_window_antitone (t T : ℝ) (ht : 0 < t)
    (hT : 0 < T) (htT : t ≤ T) (S : Finset CriticalZeros) :
    canonicalPicardMarker T hT S ≤ canonicalPicardMarker t ht S := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_canonicalPicardMarker_window_antitone.solution

