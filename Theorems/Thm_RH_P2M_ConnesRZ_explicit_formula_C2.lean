-- GENERATED statement from Prove2me f873c99e-ea18-498b-8de0-cc2ecce9d785 (accepted submission 4c8b71ed-0641-4f87-8f83-74e546c41a07, waitingintime; statement by waitingintime) :: ConnesRZ.explicit_formula_C2
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesRZ/Theorems/Thm_ConnesRZ_explicit_formula_C2.lean; its proof is the vendored theorem ConnesRZ.explicit_formula_C2 of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesRZ.explicit_formula_C2.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesRZ_explicit_formula_C2
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Vendor.P2M.Definitions.Def_Zeta23_Statement_SeamClosed
import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula

open Complex MeasureTheory ConnesRZ

open ConnesRZ

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesrz-explicit-formula-c2"]
theorem ConnesRZ.explicit_formula_C2 (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1) (weilDistribution g) := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesRZ_explicit_formula_C2.solution

end RH.P2M
