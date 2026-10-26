-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.StripLevel.logDeriv_Lam_right as RH.CMStrip.StripLevel.logDeriv_Lam_right (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 3 (gen.py --units unit2,unit3 --wave 3).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_StripLevel_logDeriv_Lam_right
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Definitions.Def_RH_CMStrip_LevelInv
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### The right edge -/

/-- **Right edge.** For `Re s > 9/2`:
`Λ'/Λ(s) = log(√q/2π) + ψ(s) − Σ_n Λ_a(n) n^{−s}`, with `Λ_a = vonMangoldtOf levelArith levelInv` the level's von
Mangoldt coefficients (`= Λ_η` on the window `n < N`, `logDeriv_F_eq_vonMangoldt_window`), `ψ = logDeriv Γ`, and
`log` the principal branch (of the positive real `√q/2π`, so `= Real.log`). -/
@[blueprint "thm:cmstrip-striplevel-logderiv-lam-right"]
theorem logDeriv_Lam_right {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.Lam s =
      Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma s
        - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s := by p2m_exact_reverting @P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_right.solution

/-! ### The left edge -/

/-! ### The zeros in a box, and the horizontal edges -/

end StripLevel

end CMStrip
end
end RH
