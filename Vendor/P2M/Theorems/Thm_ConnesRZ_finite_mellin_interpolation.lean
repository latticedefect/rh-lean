import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_finite_mellin_interpolation

open Complex MeasureTheory

namespace ConnesRZ

theorem finite_mellin_interpolation {ι : Type*} [Finite ι] (z : ι → ℂ) (hz : Function.Injective z)
    (a : ι → ℂ) : ∃ g : ℝ → ℂ, IsTest g ∧ ∀ i, mellinHat g (z i) = a i := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_finite_mellin_interpolation.solution

end ConnesRZ

