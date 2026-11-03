import Vendor.P2M.Definitions.Def_ConnesGreen_arithmetic_mass_budget
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_pole_pair_re_ge_sinh_mass
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen

theorem ConnesGreen.pole_pair_re_ge_sinh_mass (T : ℝ) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    -2 * (Real.sinh T - T) * (∫ s : ℝ, ‖g s‖ ^ 2) ≤
      (mellinHat (conv g (starInv g)) 0 + mellinHat (conv g (starInv g)) 1).re := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_pole_pair_re_ge_sinh_mass.solution

