-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015 :: BrandtBridge.Bridge.BrandtProbe.row_coeff_bound
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtProbe_row_coeff_bound.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtProbe_RowFamily_cuspMass_nonneg', 'RH_BrandtProbe_row_pairing_bound_nonprincipal'].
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
import Theorems.Thm_RH_BrandtProbe_RowFamily_cuspMass_nonneg
import Theorems.Thm_RH_BrandtProbe_row_pairing_bound_nonprincipal
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.Basic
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

/-! ### Work package O4 (O4.1, O4.2) -/

/-- **O4.1** The coefficient bound of a nonprincipal row with cusp mass `≤ 6`, for `n ≥ 1` coprime to `p`. -/
theorem _root_.P2MW.S_RH_BrandtProbe_row_coeff_bound.solution (F : RowFamily B T) (hH : 0 < B.H) (r : F.R) (hr : r ≠ F.principal)
    (hmass : F.cuspMass r ≤ 6) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have h : ‖B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r :=
    row_pairing_bound_nonprincipal (F := F) hH n hn0 hn r hr
  have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hpow : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one]
  have hm : F.cuspMass r ≤ 6 := hmass
  have h1 : (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r ≤ (n : ℝ) * Real.sqrt n * 6 := by
    have h2 : (n.divisors.card : ℝ) * Real.sqrt n ≤ (n : ℝ) * Real.sqrt n := mul_le_mul_of_nonneg_right hd hsq
    have h3 : 0 ≤ (n.divisors.card : ℝ) * Real.sqrt n := by positivity
    exact mul_le_mul h2 hm (F.cuspMass_nonneg r) (by positivity)
  calc ‖F.coeff r n‖ ≤ _ := h
    _ ≤ (n : ℝ) * Real.sqrt n * 6 := h1
    _ = 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hpow]; ring

end BrandtProbe

end

end RH
