import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Vendor.P2M.Definitions.Def_Zeta23_Statement_SeamClosed
import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_EF_lit_zeta
import Vendor.P2M.Theorems.Thm_ConnesRZArithmetic_explicit_formula_of_EF_lit
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesRZ_explicit_formula_C2 -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
open Complex MeasureTheory ConnesRZ

theorem solution (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1) (weilDistribution g) :=
  ConnesRZArithmetic.explicit_formula_of_EF_lit Zeta23.zetaSeam
    (Zeta23.WeilEF.EF_lit_zeta Zeta23.zetaSeam) g hg hgc
