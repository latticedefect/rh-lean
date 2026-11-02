import Definitions.Def_ConnesGreen_arithmetic_overlap_shift
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ContinuousLinearMap Set Filter
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen WeilDefect.MarkerStability

theorem ConnesGreen.weil_re_ge_overlap_shift_energy (R : ℝ) (hR : 0 ≤ R)
    (g : ℝ → ℂ) (hg : SupportedTest R g) :
    -arithmeticOverlapShift R * physicalTestEnergy g ≤
      (weilDistribution (conv g (starInv g))).re := by sorry

