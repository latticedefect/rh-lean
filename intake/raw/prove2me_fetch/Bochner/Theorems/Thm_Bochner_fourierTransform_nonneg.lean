import Mathlib
import Definitions.Def_PositiveDefinite

open MeasureTheory

namespace Bochner

theorem fourierTransform_nonneg
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    0 ≤ fourierTransform f ξ := by sorry

end Bochner
