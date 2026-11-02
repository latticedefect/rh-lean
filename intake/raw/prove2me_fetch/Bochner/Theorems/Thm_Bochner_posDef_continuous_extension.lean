import Mathlib
import Definitions.Def_PositiveDefinite

open MeasureTheory

namespace Bochner

theorem posDef_continuous_extension
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_pd : IsPositiveDefinite f)
    (a b : ℝ) (φ : ℝ → ℂ) (hφ_cont : Continuous φ) :
    (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).im = 0 ∧
    0 ≤ (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).re := by sorry

end Bochner
