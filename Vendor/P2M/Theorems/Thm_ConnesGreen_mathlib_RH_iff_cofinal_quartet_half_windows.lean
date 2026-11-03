import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_inner_marker
import Vendor.P2M.Definitions.Def_ConnesGreen_original_quartet
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_mathlib_RH_iff_cofinal_quartet_half_windows
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesRZQuartet ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

theorem ConnesGreen.mathlib_RH_iff_cofinal_quartet_half_windows :
    RiemannHypothesis ↔ ∀ ρ : CriticalZeros, ∀ B : ℝ,
      ∃ T : ℝ, ∃ hT : 0 < T, B < T ∧
        (1 / 2 : ℝ) • (1 : ℓ²({τ : CriticalZeros // τ ∈ quartet ρ}, ℂ) →L[ℂ]
          ℓ²({τ : CriticalZeros // τ ∈ quartet ρ}, ℂ)) ≤
            canonicalPicardMarker T hT (quartet ρ) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_mathlib_RH_iff_cofinal_quartet_half_windows.solution

