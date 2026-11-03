import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import P2M.Util
import Vendor.P2M.Sol.S_Bochner_fourierTransform_nonneg

open MeasureTheory

namespace Bochner

theorem fourierTransform_nonneg
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    0 ≤ fourierTransform f ξ := by p2m_exact_reverting @_root_.P2MW.S_Bochner_fourierTransform_nonneg.solution

end Bochner
