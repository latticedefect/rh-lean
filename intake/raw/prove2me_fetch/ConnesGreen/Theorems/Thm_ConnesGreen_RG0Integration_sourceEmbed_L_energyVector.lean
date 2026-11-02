import Definitions.Def_ConnesGreen_canonical_model
set_option autoImplicit false
open ConnesGreen WeilDefect WeilDefect.ConnesNative
noncomputable section

theorem ConnesGreen.RG0Integration.sourceEmbed_L_energyVector (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    (sourceEmbed t (problemOneL g) : Ambient t) = energyVector t g := by sorry

