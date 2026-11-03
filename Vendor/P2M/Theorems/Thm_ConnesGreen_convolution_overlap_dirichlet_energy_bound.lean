import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_convolution_overlap_dirichlet_energy_bound
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace
noncomputable section

theorem ConnesGreen.convolution_overlap_dirichlet_energy_bound (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) (x : ℝ) :
    ‖conv g (starInv g) x‖ ≤
      2 * ((∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2) +
        (1 / 4 : ℝ) * (∫ s : ℝ, ‖g s‖ ^ 2)) * max (2 * T - |x|) 0 := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_convolution_overlap_dirichlet_energy_bound.solution

