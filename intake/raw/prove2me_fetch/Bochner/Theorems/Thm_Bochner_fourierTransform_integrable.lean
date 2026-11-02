import Mathlib
import Definitions.Def_PositiveDefinite

open MeasureTheory

namespace Bochner

theorem fourierTransform_integrable
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) :
    Integrable (fourierTransform f) (volume : Measure ℝ) := by sorry

end Bochner
