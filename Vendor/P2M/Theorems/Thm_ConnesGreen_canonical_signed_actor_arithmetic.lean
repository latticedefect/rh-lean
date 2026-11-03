import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_actors
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_canonical_signed_actor_arithmetic
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem ConnesGreen.canonical_signed_actor_arithmetic (T : ℝ) (hT : 0 < T) (g : ℝ → ℂ) (hg : SupportedTest T g) :
    ‖(canonicalPositiveSynthesis T hT).adjoint (sourceEmbed T (problemOneL g))‖ ^ 2 -
      ‖(canonicalNegativeSynthesis T hT).adjoint (sourceEmbed T (problemOneL g))‖ ^ 2 =
        (weilDistribution (conv g (starInv g))).re := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_canonical_signed_actor_arithmetic.solution

