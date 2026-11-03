import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_exists_pair_localization

open Complex MeasureTheory

namespace ConnesRZ

theorem exists_pair_localization :
∀ s : ℂ, IsCriticalZero s → s.re ≠ 1 / 2 →
      ∃ g : ℝ → ℂ, IsTest g ∧
        IsCriticalZero (1 - (starRingEnd ℂ) s) ∧
        0 < zeroMult s ∧ 0 < zeroMult (1 - (starRingEnd ℂ) s) ∧
        mellinHat g s = 1 ∧ mellinHat g (1 - (starRingEnd ℂ) s) = -1 ∧
        ∃ r : ℝ, r < 1 ∧ HasSum
          (fun ρ : {z : ℂ // IsCriticalZero z} =>
            if ρ.1 = s ∨ ρ.1 = 1 - (starRingEnd ℂ) s then 0 else
              ((zeroMult ρ.1 : ℂ) * (mellinHat g ρ.1 *
                (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) ρ.1)))).re) r := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_exists_pair_localization.solution

end ConnesRZ

