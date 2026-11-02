import Definitions.Def_ConnesRZ_weil_defs
import Definitions.Def_Zeta23_Statement_SeamClosed
import Definitions.Def_Zeta23_ExplicitFormula
open Complex MeasureTheory ConnesRZ

theorem ConnesRZ.explicit_formula_C2 (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * mellinHat g ρ.1) (weilDistribution g) := by sorry

