import Definitions.Def_ConnesRZ_weil_defs

open Complex MeasureTheory

namespace ConnesRZ

theorem finite_mellin_exceptional (g : ℝ → ℂ) (hg : IsTest g) (ε : ℝ) (hε : 0 < ε) :
    {z : ℂ | IsCriticalZero z ∧ ε ≤ ‖mellinHat g z‖}.Finite := by sorry

end ConnesRZ

