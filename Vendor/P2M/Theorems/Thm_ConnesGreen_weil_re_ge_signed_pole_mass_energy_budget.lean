import Vendor.P2M.Definitions.Def_ConnesGreen_arithmetic_mass_budget
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_weil_re_ge_signed_pole_mass_energy_budget
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen

theorem ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget
    (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (Zeta23.EF.gammaBracket B -
      (Zeta23.EF.gammaBracket B - Zeta23.EF.gammaBracket 0) *
        (2 * B * T / Real.pi) - 2 * (Real.sinh T - T)) * (∫ s : ℝ, ‖g s‖ ^ 2) -
      min (2 * activePrimeWeight T * (∫ s : ℝ, ‖g s‖ ^ 2))
        (8 * T * activePrimeWeight T * physicalTestEnergy g) ≤
          (weilDistribution (conv g (starInv g))).re := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_weil_re_ge_signed_pole_mass_energy_budget.solution

