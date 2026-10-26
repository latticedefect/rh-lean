-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.StripLevel.logDeriv_Lam_left_swap as RH.CMStrip.StripLevel.logDeriv_Lam_left_swap (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_StripLevel_logDeriv_Lam_left_swap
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
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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

/-! ### The left edge -/

/-- **Left edge, swap form.** `Λ'/Λ(s) = −(Λ_D)'/Λ_D(2−s)` for every `s` (`Λ_D = completed D coeff q`), by
`completed_swap` and the chain rule. No Gamma hypotheses are needed: both sides are `0` at a zero by the Lean
convention `logDeriv = deriv / f`. -/
@[blueprint "thm:cmstrip-striplevel-logderiv-lam-left-swap"]
theorem logDeriv_Lam_left_swap (s : ℂ) :
    logDeriv L.Lam s = -logDeriv (completed L.D L.coeff L.q) (2 - s) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_left_swap.solution

/-! ### The zeros in a box, and the horizontal edges -/

end StripLevel

end CMStrip
end
end RH
