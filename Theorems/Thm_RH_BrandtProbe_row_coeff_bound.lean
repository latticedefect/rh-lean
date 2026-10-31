-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtProbe.row_coeff_bound as RH.BrandtProbe.row_coeff_bound (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtProbe_row_coeff_bound
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Definitions.Def_RH_BrandtProbe_ProbeClauses
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-! ### Named inputs -/

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

/-- **O4.1** The coefficient bound of a nonprincipal row with cusp mass `≤ 6`, for `n ≥ 1` coprime to `p`. -/
@[blueprint "thm:brandtprobe-row-coeff-bound"]
theorem row_coeff_bound (F : RowFamily B T) (hH : 0 < B.H) (r : F.R) (hr : r ≠ F.principal)
    (hmass : F.cuspMass r ≤ 6) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by p2m_exact_reverting @P2MW.S_RH_BrandtProbe_row_coeff_bound.solution

end BrandtProbe

end

end RH
