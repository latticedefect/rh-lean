import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_quartet_coefficient_energy_separation

open Complex
open scoped BigOperators

theorem ConnesRZ.quartet_coefficient_energy_separation (s : ℂ) (hs : IsCriticalZero s) (hoff : s.re ≠ 1 / 2) :
    let Q : Finset ℂ := {s, (starRingEnd ℂ) s, 1 - (starRingEnd ℂ) s, 1 - s}
    ∃ g : ℝ → ℂ, IsTest g ∧
      (∀ z ∈ Q, mellinHat g z = if z.re = s.re then 1 else -1) ∧
      Summable (fun ρ : {z : ℂ // IsCriticalZero z} =>
        if ρ.1 ∈ Q then 0 else (zeroMult ρ.1 : ℝ) * ‖mellinHat g ρ.1‖ ^ 2) ∧
      (∑' ρ : {z : ℂ // IsCriticalZero z},
        if ρ.1 ∈ Q then 0 else (zeroMult ρ.1 : ℝ) * ‖mellinHat g ρ.1‖ ^ 2) < 1 / 2 ∧
      (∑' ρ : {z : ℂ // IsCriticalZero z},
        ‖if ρ.1 ∈ Q then 0 else (zeroMult ρ.1 : ℂ) *
          (mellinHat g ρ.1 * (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) ρ.1)))‖) < 1 / 2 ∧
      (weilDistribution (conv g (starInv g))).re < -(1 / 2) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_quartet_coefficient_energy_separation.solution

