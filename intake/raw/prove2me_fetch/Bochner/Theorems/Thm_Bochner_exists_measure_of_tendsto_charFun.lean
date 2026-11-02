import Mathlib
import Definitions.Def_PositiveDefinite

open MeasureTheory

namespace Bochner

theorem exists_measure_of_tendsto_charFun
    (μ : ℕ → Measure ℝ) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (g : ℝ → ℂ) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, Filter.Tendsto (fun n => charFun (μ n) t) Filter.atTop (nhds (g t))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t : ℝ, charFun ν t = g t := by sorry

end Bochner
