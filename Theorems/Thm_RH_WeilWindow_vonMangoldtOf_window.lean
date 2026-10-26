-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilWindow.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.WeilWindow.vonMangoldtOf_window as RH.WeilWindow.vonMangoldtOf_window (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WeilWindow_vonMangoldtOf_window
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
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open scoped BigOperators
open Complex Filter Topology ArithmeticFunction

namespace WeilWindow
open BrandtProbe BrandtTower CMStrip

/-- **Locality of the von Mangoldt coefficients.** If `a = c · b` below `N` (with `a ⋆ a' = 1`, `b ⋆ b' = 1`, `c ≠ 0`),
then `Λ_a = Λ_b` below `N`: the scalar cancels between `a · log` and `a'`. -/
@[blueprint "thm:weilwindow-vonmangoldtof-window"]
theorem vonMangoldtOf_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hw : ∀ n, n < N → a n = c * b n) :
    ∀ n, n < N → vonMangoldtOf a a' n = vonMangoldtOf b b' n := by p2m_exact_reverting @P2MW.S_RH_WeilWindow_vonMangoldtOf_window.solution

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

end WeilWindow

end

end RH
