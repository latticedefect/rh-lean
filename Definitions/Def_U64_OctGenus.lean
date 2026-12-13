-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.g2F2Order, RH.GluedGenus.g2Degree, RH.GluedGenus.g2Mass, RH.GluedGenus.octGenus, RH.GluedGenus.g2Exps
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.GluedGenus

section

/-- `|G₂(𝔽₂)| = q⁶ (q⁶ − 1)(q² − 1)` at `q = 2`. -/
def g2F2Order : ℕ := 2 ^ 6 * (2 ^ 6 - 1) * (2 ^ 2 - 1)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The degree `p + p² + ⋯ + p⁶` of the Hecke operator of the small coweight of `G₂` at `p`. -/
def g2Degree (p : ℕ) : ℕ := ∑ j ∈ Finset.range 6, p ^ (j + 1)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- Gross's mass of `G₂` over `ℤ`, `|ζ(−1) ζ(−5)| / 4`, with `ζ(1 − 2k) = −B_{2k}/(2k)` and Mathlib's Bernoulli
numbers. -/
noncomputable def g2Mass : ℚ := |bernoulli 2 / 2| * |bernoulli 6 / 6| / 4

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- **The octonion genus** (`G₂` over `ℤ`): one class of weight `|G₂(𝔽₂)|`, gluing at `p` the Hecke degree
`p + ⋯ + p⁶` of the small coweight, rank 7 (the dimension of its holonomy), and `E8`'s theta series (the octavians' norm
form). On the proof path it is the octonion member of the glued genera, after `E8` (rank 8) and the quaternion genera. -/
abbrev octGenus : GluedGenus where
  ι := Fin 1
  rank := 7
  aut _ := g2F2Order
  aut_pos _ := by decide
  nbr p _ _ := g2Degree p
  theta := rank8.theta

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The exponents `0, 1, …, 6` of the octonion holonomy `ε⁰ ⊕ ⋯ ⊕ ε⁶`. -/
def g2Exps : Fin 7 → ℕ := fun i => i

end

end RH.GluedGenus
