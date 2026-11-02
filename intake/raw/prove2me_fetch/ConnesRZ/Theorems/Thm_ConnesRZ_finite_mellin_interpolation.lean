import Definitions.Def_ConnesRZ_weil_defs

open Complex MeasureTheory

namespace ConnesRZ

theorem finite_mellin_interpolation {ι : Type*} [Finite ι] (z : ι → ℂ) (hz : Function.Injective z)
    (a : ι → ℂ) : ∃ g : ℝ → ℂ, IsTest g ∧ ∀ i, mellinHat g (z i) = a i := by sorry

end ConnesRZ

