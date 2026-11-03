import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_RG0Integration_sourceEmbed_L_energyVector
set_option autoImplicit false
open ConnesGreen WeilDefect WeilDefect.ConnesNative
noncomputable section

theorem ConnesGreen.RG0Integration.sourceEmbed_L_energyVector (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    (sourceEmbed t (problemOneL g) : Ambient t) = energyVector t g := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_RG0Integration_sourceEmbed_L_energyVector.solution

