-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilWindow.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_WeilWindow_WindowPositive: WindowPositive.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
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
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Definitions.Def_RH_BrandtProbe_ProbeClauses
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_WeilWindow_WeilOf
import Definitions.Def_RH_WeilWindow_WeilCriterionOf
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open scoped BigOperators
open Complex Filter Topology ArithmeticFunction

namespace WeilWindow
open WeilParity BrandtProbe BrandtTower CMStrip

/-- Positivity on the window: `g` supported in `|u| < (log N)/2`, so that `conv g g` is supported in `|u| < log N` and
the comb of `weilOf _ _ _ (conv g g)` sees only `n < N`, where a Brandt row with window `N` is exact. -/
def WindowPositive (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
    0 ≤ (weilOf a a' k (conv g g)).re ∧ (weilOf a a' k (conv g g)).im = 0

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

end WeilWindow

end

end RH
