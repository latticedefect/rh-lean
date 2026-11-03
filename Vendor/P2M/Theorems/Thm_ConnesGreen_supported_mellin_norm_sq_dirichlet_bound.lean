import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_supported_mellin_norm_sq_dirichlet_bound
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace
noncomputable section

theorem ConnesGreen.supported_mellin_norm_sq_dirichlet_bound (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) (z : ℂ) :
    ‖mellinHat g z‖ ^ 2 ≤
      8 * T ^ 2 * Real.exp (2 * |z.re - 1 / 2| * T) *
        ((∫ s : ℝ, ‖iteratedDeriv 1 g s‖ ^ 2) +
          (1 / 4 : ℝ) * (∫ s : ℝ, ‖g s‖ ^ 2)) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_supported_mellin_norm_sq_dirichlet_bound.solution

