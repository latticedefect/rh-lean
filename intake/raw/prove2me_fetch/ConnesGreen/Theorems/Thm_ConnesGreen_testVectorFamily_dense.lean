import Theorems.Thm_ConnesGreen_RG0Integration_sourceEmbed_L_energyVector
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
open Filter Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

theorem ConnesGreen.testVectorFamily_dense (t : ℝ) (ht : 0 < t) : DenseRange (fun g : {g : ℝ → ℂ // SupportedTest t g} => sourceEmbed t (problemOneL g.1)) := by sorry

