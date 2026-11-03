import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_prime_convolution_zero_small_support
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem ConnesGreen.prime_convolution_zero_small_support (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) (hT : 2 * T ≤ Real.log 2) :
    primeSum (conv g (starInv g)) = 0 := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_prime_convolution_zero_small_support.solution

