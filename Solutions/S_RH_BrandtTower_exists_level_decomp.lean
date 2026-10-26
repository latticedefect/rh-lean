-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelFull.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.exists_level_decomp
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_exists_level_decomp.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from LevelFull.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

lemma _root_.P2MW.S_RH_BrandtTower_exists_level_decomp.solution (hp : p.Prime) (n : ℕ) (hn0 : 0 < n) :
    ∃ k m, 0 < m ∧ Nat.Coprime m p ∧ n = p ^ k * m := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' p hp.ne_one
  refine ⟨k, m, ?_, ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm, h⟩
  rcases Nat.eq_zero_or_pos m with rfl | h'
  · simp at h; omega
  · exact h'

end BrandtTower

end

end RH
