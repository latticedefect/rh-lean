import Vendor.P2M.Definitions.Def_ConnesGreen_arithmetic_mass_budget
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen
namespace ConnesGreen
def primeOverlapLoss (T : ℝ) (g : ℝ → ℂ) : ℝ :=
  ∑ n ∈ activePrimePowerFinset T,
    2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) *
      min (∫ s : ℝ, ‖g s‖ ^ 2)
        (2 * physicalTestEnergy g * max (2 * T - Real.log n) 0)
end ConnesGreen
