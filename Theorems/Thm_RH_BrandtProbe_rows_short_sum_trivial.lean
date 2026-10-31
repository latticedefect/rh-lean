-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtProbe.rows_short_sum_trivial as RH.BrandtProbe.rows_short_sum_trivial (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtProbe_rows_short_sum_trivial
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
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-- **The trivial bound** on the short sums (Deligne pointwise, no cancellation): what a sieve has to beat. -/
@[blueprint "thm:brandtprobe-rows-short-sum-trivial"]
theorem rows_short_sum_trivial (hH : 0 < B.H) (K : ℕ) (hp : ∀ n, 0 < n → n < K → Nat.Coprime n p) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * ∑ r, F.cuspMass r := by p2m_exact_reverting @P2MW.S_RH_BrandtProbe_rows_short_sum_trivial.solution

/-! ### Named inputs -/

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
