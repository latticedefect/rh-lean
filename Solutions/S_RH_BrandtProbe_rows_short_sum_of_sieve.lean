-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015 :: BrandtBridge.Bridge.BrandtProbe.rows_short_sum_of_sieve
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtProbe_rows_short_sum_of_sieve.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtProbe.lean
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

/-- **O1.3** The sieve bounds the sum of the short sums (Cauchy–Schwarz over the rows). -/
theorem _root_.P2MW.S_RH_BrandtProbe_rows_short_sum_of_sieve.solution (F : RowFamily B T) {C ε : ℝ} (hs : RowSieve F C ε) (K : ℕ) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      Real.sqrt ((Fintype.card F.R : ℝ) *
        (C * ((p : ℝ) + K) ^ (1 + ε) * (∑ n ∈ Finset.Ico 1 K, ‖a n‖ ^ 2) * ∑ r, F.cuspMass r ^ 2)) := by
  have hnn : 0 ≤ ∑ r, ‖F.shortSum r a K‖ ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hcs : (∑ r, ‖F.shortSum r a K‖) ^ 2 ≤ (Fintype.card F.R : ℝ) * ∑ r, ‖F.shortSum r a K‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset F.R) (fun _ => (1 : ℝ)) (fun r => ‖F.shortSum r a K‖)
    simpa [mul_comm] using this
  have h0 : 0 ≤ ∑ r, ‖F.shortSum r a K‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
  apply Real.le_sqrt_of_sq_le
  calc (∑ r, ‖F.shortSum r a K‖) ^ 2 ≤ (Fintype.card F.R : ℝ) * ∑ r, ‖F.shortSum r a K‖ ^ 2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs K a) (Nat.cast_nonneg _)

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
