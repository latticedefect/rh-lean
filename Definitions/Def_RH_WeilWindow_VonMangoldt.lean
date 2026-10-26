-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilWindow.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_WeilWindow_VonMangoldt: logC, vonMangoldtOf.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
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
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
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
open BrandtProbe BrandtTower CMStrip

/-- `log n` as a complex arithmetic function. -/
def logC : ArithmeticFunction ℂ := ⟨fun n => ((Real.log n : ℝ) : ℂ), by simp⟩

/-- The von Mangoldt coefficients of `a`, given a Dirichlet inverse `a'` of `a`: `Λ_a = (a · log) ⋆ a'`. -/
def vonMangoldtOf (a a' : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := (ArithmeticFunction.pmul a logC) * a'

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

end WeilWindow

end

end RH
