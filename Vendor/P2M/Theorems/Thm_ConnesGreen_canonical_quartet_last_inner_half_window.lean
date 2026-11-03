import Vendor.P2M.Definitions.Def_ConnesGreen_original_quartet
import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import Vendor.P2M.Definitions.Def_ConnesGreen_small_support_constants
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_canonical_quartet_last_inner_half_window
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open ConnesRZQuartet

theorem ConnesGreen.canonical_quartet_last_inner_half_window (ρ : CriticalZeros)
    (hoff : ρ.1.re ≠ 1 / 2) :
    ∃ c : ℝ, positiveSupportRadius ≤ c ∧
      ∀ T : ℝ, ∀ hT : 0 < T,
        ((1 / 2 : ℝ) • (1 : ℓ²({τ : CriticalZeros // τ ∈ quartet ρ}, ℂ) →L[ℂ]
          ℓ²({τ : CriticalZeros // τ ∈ quartet ρ}, ℂ)) ≤
            canonicalPicardMarker T hT (quartet ρ) ↔ T ≤ c) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_canonical_quartet_last_inner_half_window.solution

