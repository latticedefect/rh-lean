import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import P2M.Util
import Vendor.P2M.Sol.S_Bochner_exists_measure_of_tendsto_charFun

open MeasureTheory

namespace Bochner

theorem exists_measure_of_tendsto_charFun
    (μ : ℕ → Measure ℝ) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (g : ℝ → ℂ) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, Filter.Tendsto (fun n => charFun (μ n) t) Filter.atTop (nhds (g t))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t : ℝ, charFun ν t = g t := by p2m_exact_reverting @_root_.P2MW.S_Bochner_exists_measure_of_tendsto_charFun.solution

end Bochner
