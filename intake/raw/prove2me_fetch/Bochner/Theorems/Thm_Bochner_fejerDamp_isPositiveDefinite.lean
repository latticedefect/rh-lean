import Mathlib
import Definitions.Def_PositiveDefinite

open MeasureTheory

namespace Bochner

theorem fejerDamp_isPositiveDefinite
    (f : ℝ → ℂ) (hf_pd : IsPositiveDefinite f) (T : ℝ) (hT : 0 < T) :
    IsPositiveDefinite (fun u : ℝ => ((max (1 - |u| / T) 0 : ℝ) : ℂ) * f u) := by sorry

end Bochner
