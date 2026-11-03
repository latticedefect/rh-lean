import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_finite_mellin_exceptional

open Complex MeasureTheory

namespace ConnesRZ

theorem finite_mellin_exceptional (g : ℝ → ℂ) (hg : IsTest g) (ε : ℝ) (hε : 0 < ε) :
    {z : ℂ | IsCriticalZero z ∧ ε ≤ ‖mellinHat g z‖}.Finite := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_finite_mellin_exceptional.solution

end ConnesRZ

