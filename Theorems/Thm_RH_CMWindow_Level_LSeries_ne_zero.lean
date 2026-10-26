-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMWindow.Level.LSeries_ne_zero as RH.CMWindow.Level.LSeries_ne_zero (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMWindow_Level_LSeries_ne_zero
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
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex
open scoped Real

namespace CMWindow.Level

variable (L : Level)

@[blueprint "thm:cmwindow-level-lseries-ne-zero"]
theorem LSeries_ne_zero (s : ℂ) (hs : 7 / 2 ≤ s.re) : LSeries L.coeff s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_CMWindow_Level_LSeries_ne_zero.solution

end CMWindow.Level

namespace CMStrip
open WeilWindow CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### The right edge -/

/-! ### The left edge -/

/-! ### The zeros in a box, and the horizontal edges -/

end StripLevel

end CMStrip
end
end RH
