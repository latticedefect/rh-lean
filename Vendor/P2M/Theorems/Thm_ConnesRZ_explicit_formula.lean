import Mathlib
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_explicit_formula

open Complex

namespace ConnesRZ

theorem explicit_formula (g : ℝ → ℂ) (hg : IsTest g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1)
      (weilDistribution g) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_explicit_formula.solution

end ConnesRZ
