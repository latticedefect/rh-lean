import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import Mathlib.Analysis.Normed.Operator.Extend
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_exists_original_window_inclusion
open ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped InnerProductSpace

theorem ConnesGreen.exists_original_window_inclusion (t T : ℝ) (ht : 0 < t) (hT : 0 < T) (htT : t ≤ T) :
    ∃ U : Physical t →ₗᵢ[ℂ] Physical T,
      ∀ g : ℝ → ℂ, ∀ hg : SupportedTest t g,
        U (sourceEmbed t (problemOneL g)) = sourceEmbed T (problemOneL g) := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_exists_original_window_inclusion.solution

