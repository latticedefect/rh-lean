-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Congruence691) :: RH.GluedGenus.d16Neighbours, RH.GluedGenus.WardBalanced16, RH.GluedGenus.cuspT, RH.GluedGenus.cuspEigen, RH.GluedGenus.d16Exps
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Congruence691.lean; laid out at the pin as module Plans.Dec12.Congruence691 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Prime.Defs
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

/-- The number of isotropic lines of a split quadratic space of dimension 16 over `𝔽_p`, `(p⁸ - 1)(p⁷ + 1)/(p - 1)`:
the number of `p`-neighbours of an even unimodular lattice of rank 16. -/
def d16Neighbours (p : ℕ) : ℕ := ∑ j ∈ Finset.range 15, p ^ j + p ^ 7

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- At every prime the rank-16 gluing has `d16Neighbours p` neighbours per class and is reciprocal. This holds at 2 by
the receipt (`ward_rank16_two`, `balancedAt_rank16_two`); at the odd primes it is a hypothesis on `nbrOdd`. -/
def WardBalanced16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : Prop :=
  ∀ p, p.Prime → (∀ i, ∑ j, (rank16 nbrOdd).nbr p i j = d16Neighbours p) ∧ BalancedAt (rank16 nbrOdd) p

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The multiplier `t(p)`: the number of `p`-neighbours of `E8 ⊕ E8` that are `D16⁺`, over 405. -/
def cuspT (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) : ℕ := (rank16 nbrOdd).nbr p 0 1 / 405

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The cusp eigen-system of rank 16: `d16Neighbours p - 691 t(p)`. -/
def cuspEigen (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (p : ℕ) : ℚ := (d16Neighbours p : ℚ) - 691 * (cuspT nbrOdd p : ℚ)

end

end RH.GluedGenus

namespace RH.GluedGenus

section

/-- The exponents of the Eisenstein representation of rank 16: `ε⁰, …, ε¹⁴, ε⁷`. -/
def d16Exps : Fin 16 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 7]

end

end RH.GluedGenus
