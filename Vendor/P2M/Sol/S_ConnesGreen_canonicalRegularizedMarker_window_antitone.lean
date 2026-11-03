import Vendor.P2M.Theorems.Thm_ConnesGreen_exists_original_window_actor_inclusion
import Vendor.P2M.Theorems.Thm_WeilDefect_MarkerStability_regularized_marker_isometric_compression
import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesGreen_canonicalRegularizedMarker_window_antitone -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open WeilDefect.MarkerStability
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
open Filter Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
theorem solution (t T : ℝ) (ht : 0 < t)
    (hT : 0 < T) (htT : t ≤ T) (S : Finset CriticalZeros) (ε : ℝ) (hε : 0 < ε) :
    canonicalRegularizedMarker T hT S ε ≤ canonicalRegularizedMarker t ht S ε := by
  obtain ⟨U, _, _, hP, hM⟩ := exists_original_window_actor_inclusion t T ht hT htT S
  have h := regularized_marker_isometric_compression U
    (canonicalPositiveSynthesis T hT) (canonicalSelectedSynthesis T hT S) ε hε
  rw [hP, hM] at h
  exact h
