import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Vendor.P2M.Definitions.Def_Zeta23_Statement_SeamClosed
import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_explicit_formula_C2
open Complex MeasureTheory ConnesRZ

theorem ConnesRZ.explicit_formula_C2 (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1) (weilDistribution g) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_explicit_formula_C2.solution

