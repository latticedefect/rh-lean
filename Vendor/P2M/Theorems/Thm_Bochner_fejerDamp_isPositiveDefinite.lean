import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import P2M.Util
import Vendor.P2M.Sol.S_Bochner_fejerDamp_isPositiveDefinite

open MeasureTheory

namespace Bochner

theorem fejerDamp_isPositiveDefinite
    (f : ℝ → ℂ) (hf_pd : IsPositiveDefinite f) (T : ℝ) (hT : 0 < T) :
    IsPositiveDefinite (fun u : ℝ => ((max (1 - |u| / T) 0 : ℝ) : ℂ) * f u) := by p2m_exact_reverting @_root_.P2MW.S_Bochner_fejerDamp_isPositiveDefinite.solution

end Bochner
