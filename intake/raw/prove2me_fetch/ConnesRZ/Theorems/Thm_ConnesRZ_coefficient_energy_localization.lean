import Definitions.Def_ConnesRZ_weil_defs

open Complex
open scoped BigOperators

theorem ConnesRZ.coefficient_energy_localization (S : Finset {s : ℂ // IsCriticalZero s}) (a : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, IsTest g ∧ (∀ ρ ∈ S, mellinHat g ρ.1 = a ρ.1) ∧
      Summable (fun ρ : {s : ℂ // IsCriticalZero s} =>
        if ρ ∈ S then 0 else (zeroMult ρ.1 : ℝ) * ‖mellinHat g ρ.1‖ ^ 2) ∧
      (∑' ρ : {s : ℂ // IsCriticalZero s},
        if ρ ∈ S then 0 else (zeroMult ρ.1 : ℝ) * ‖mellinHat g ρ.1‖ ^ 2) < ε := by sorry

