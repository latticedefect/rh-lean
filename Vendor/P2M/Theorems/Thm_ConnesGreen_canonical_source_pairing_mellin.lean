import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_actors
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_canonical_source_pairing_mellin
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem ConnesGreen.canonical_source_pairing_mellin (t : ℝ) (ht : 0 < t) (g : ℝ → ℂ) (hg : SupportedTest t g) (ρ : CriticalZeros) :
    ⟪sourceEmbed t (actualGreenSource ρ), sourceEmbed t (problemOneL g)⟫_ℂ = mellinHat g ρ.1 := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_canonical_source_pairing_mellin.solution

