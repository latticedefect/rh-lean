-- GENERATED from openai-math/lean/OAI/Bridge/GraphRH.lean @ d95f025cd :: OAI.Bridge.GraphRH.deligne_sq_le
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/GraphRH.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_GraphRH_deligne_sq_le.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section

namespace GraphRH
open CMWindow

/-- **Deligne at a prime:** `λ_f(ℓ)² ≤ 4ℓ`. -/
theorem _root_.P2MW.S_RH_GraphRH_deligne_sq_le.solution (L : Level) (f : L.iota) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (L.lam f ℓ) ^ 2 ≤ 4 * ℓ := by
  have hd := L.deligne f ℓ
  have hcard : (ℓ.divisors.card : ℝ) = 2 := by
    rw [Nat.Prime.divisors hℓ, Finset.card_pair hℓ.one_lt.ne]; norm_num
  rw [hcard] at hd
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (Nat.cast_nonneg ℓ)
  have h2 : |L.lam f ℓ| ^ 2 ≤ (2 * Real.sqrt ℓ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow, hs] at h2
  linarith

end GraphRH

end

end RH
