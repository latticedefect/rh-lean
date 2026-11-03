import Vendor.P2M.Definitions.Def_ConnesGreen_prime_overlap_loss
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_prime_convolution_overlap_mass_bound
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen

theorem ConnesGreen.prime_convolution_overlap_mass_bound (T : ℝ) (g : ℝ → ℂ)
    (hg : SupportedTest T g) :
    ‖primeSum (conv g (starInv g))‖ ≤ primeOverlapLoss T g := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_prime_convolution_overlap_mass_bound.solution

