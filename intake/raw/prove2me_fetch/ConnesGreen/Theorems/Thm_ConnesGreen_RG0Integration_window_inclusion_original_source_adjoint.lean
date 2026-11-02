import Theorems.Thm_ConnesGreen_RG0Integration_sourceEmbed_L_energyVector
import Definitions.Def_ConnesGreen_RG0_source_constructors
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open Filter Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

theorem ConnesGreen.RG0Integration.window_inclusion_original_source_adjoint (t T : ℝ) (ht : 0 < t) (hT : 0 < T)
    (htT : t ≤ T) (U : Physical t →ₗᵢ[ℂ] Physical T)
    (hU : ∀ g : ℝ → ℂ, ∀ hg : SupportedTest t g,
      U (sourceEmbed t (problemOneL g)) = sourceEmbed T (problemOneL g))
    (ρ : CriticalZeros) :
    U.toContinuousLinearMap.adjoint (sourceEmbed T (actualGreenSource ρ)) =
      sourceEmbed t (actualGreenSource ρ) := by sorry

