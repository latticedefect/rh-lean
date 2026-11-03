import Vendor.P2M.Definitions.Def_ConnesGreen_prime_overlap_loss
import Vendor.P2M.Definitions.Def_ConnesGreen_finite_selected_correction
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ContinuousLinearMap Set Filter
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen WeilDefect.MarkerStability
namespace ConnesGreen
noncomputable def arithmeticEnergyShift (R : ℝ) : ℝ :=
  4 * max (-Zeta23.EF.gammaBracket 0) 0 +
    16 * R ^ 2 * Real.exp R + 8 * R * activePrimeWeight R
def primeOverlapEnergyCost (R : ℝ) : ℝ :=
  ∑ n ∈ activePrimePowerFinset R,
    4 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * max (2*R-Real.log n) 0
def arithmeticOverlapShift (R : ℝ) : ℝ :=
  4 * max (-Zeta23.EF.gammaBracket 0) 0 +
    min (16*R^2*Real.exp R) (8*(Real.sinh R-R)) + primeOverlapEnergyCost R
end ConnesGreen
