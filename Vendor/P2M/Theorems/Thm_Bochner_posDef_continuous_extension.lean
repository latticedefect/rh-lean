import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import P2M.Util
import Vendor.P2M.Sol.S_Bochner_posDef_continuous_extension

open MeasureTheory

namespace Bochner

theorem posDef_continuous_extension
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_pd : IsPositiveDefinite f)
    (a b : ℝ) (φ : ℝ → ℂ) (hφ_cont : Continuous φ) :
    (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).im = 0 ∧
    0 ≤ (∫ x in a..b, ∫ y in a..b,
        (starRingEnd ℂ) (φ x) * φ y * f (x - y)).re := by p2m_exact_reverting @_root_.P2MW.S_Bochner_posDef_continuous_extension.solution

end Bochner
