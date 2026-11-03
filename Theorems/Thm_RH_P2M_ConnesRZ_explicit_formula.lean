-- GENERATED statement from Prove2me 57f950e0-75ff-4e78-8619-c0ced98597f5 (accepted submission 4439b223-de58-4509-a560-02a931fc86ac, waitingintime; statement by Lucas) :: ConnesRZ.explicit_formula
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesRZ/Theorems/Thm_ConnesRZ_explicit_formula.lean; its proof is the vendored theorem ConnesRZ.explicit_formula of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesRZ.explicit_formula.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesRZ_explicit_formula
import Mathlib
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs

open Complex

open ConnesRZ

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesrz-explicit-formula"]
theorem ConnesRZ.explicit_formula (g : ℝ → ℂ) (hg : IsTest g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1)
      (weilDistribution g) := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesRZ_explicit_formula.solution

end RH.P2M
