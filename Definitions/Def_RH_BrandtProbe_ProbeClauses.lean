-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_BrandtProbe_ProbeClauses: ProbeClauses.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-! ### Named inputs -/

/-- **The two clauses of the contract against the target `T` (shape only).** The probe `J` is a parameter; the low
clause is a `β`-free polynomial bound, the high clause bounds the error to the target's signal through the target's
zero supremum `T.beta`. -/
structure ProbeClauses (θ c ω σ : ℝ) (T : Target) (J : ℝ → ℂ) : Prop where
  low : J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω))
  high : (fun x => J x - T.signal c x) =O[atTop] (fun x : ℝ => x ^ (T.beta + c - σ))

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
