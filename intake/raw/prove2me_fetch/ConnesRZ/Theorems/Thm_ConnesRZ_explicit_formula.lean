import Mathlib
import Definitions.Def_ConnesRZ_weil_defs

open Complex

namespace ConnesRZ

theorem explicit_formula (g : ℝ → ℂ) (hg : IsTest g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1)
      (weilDistribution g) := by sorry

end ConnesRZ
