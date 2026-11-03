import Vendor.P2M.Theorems.Thm_ConnesGreen_RG0Integration_window_inclusion_original_source_adjoint
import Vendor.P2M.Theorems.Thm_ConnesGreen_exists_original_window_inclusion
import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_actors
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_exists_original_window_actor_inclusion
open Complex ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

/-- Original nested physical carriers and both ORIGINAL actor compressions
are constructed, not assumed. All actual source columns are retained. -/
theorem ConnesGreen.exists_original_window_actor_inclusion (t T : ℝ) (ht : 0 < t)
    (hT : 0 < T) (htT : t ≤ T) (S : Finset CriticalZeros) :
    ∃ U : Physical t →ₗᵢ[ℂ] Physical T,
      (∀ g : ℝ → ℂ, ∀ hg : SupportedTest t g,
        U (sourceEmbed t (problemOneL g)) = sourceEmbed T (problemOneL g)) ∧
      (∀ ρ : CriticalZeros,
        U.toContinuousLinearMap.adjoint (sourceEmbed T (actualGreenSource ρ)) =
          sourceEmbed t (actualGreenSource ρ)) ∧
      U.toContinuousLinearMap.adjoint ∘L canonicalPositiveSynthesis T hT =
        canonicalPositiveSynthesis t ht ∧
      U.toContinuousLinearMap.adjoint ∘L canonicalSelectedSynthesis T hT S =
        canonicalSelectedSynthesis t ht S := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_exists_original_window_actor_inclusion.solution

