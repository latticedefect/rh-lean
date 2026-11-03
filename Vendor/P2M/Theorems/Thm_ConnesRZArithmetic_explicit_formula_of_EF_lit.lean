import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula
import Vendor.P2M.Definitions.Def_Zeta23_Statement
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZArithmetic_explicit_formula_of_EF_lit
set_option autoImplicit false
open Complex MeasureTheory Set
noncomputable section

theorem ConnesRZArithmetic.explicit_formula_of_EF_lit (hs : Zeta23.ZetaSeam)
    (hEF : Zeta23.EF.EF_lit (Zeta23.zetaZeros hs)) (g : ℝ → ℂ)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // ConnesRZ.IsCriticalZero s} =>
      (ConnesRZ.zeroMult ρ.1 : ℂ) * ConnesRZ.mellinHat g ρ.1)
      (ConnesRZ.weilDistribution g) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZArithmetic_explicit_formula_of_EF_lit.solution

