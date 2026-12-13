-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Chirality.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Chirality) :: RH.GluedGenus.frob_golden
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Chirality.lean; laid out at the pin as module Plans.Dec12.Chirality = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_frob_golden
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic

namespace RH.GluedGenus

section
open Real

/-- **Frobenius chooses the chirality.** In a field `K` of characteristic `p ∉ {2, 5}`, a root `x` of `x² = x + 1` has
`x^p = x` when `p ≡ ±1 (mod 5)`, and `x^p = 1 − x` (the other root) when `p ≡ ±2 (mod 5)`. On the proof path it is the
Frobenius at `p` fixing the golden root at the primes split in `ℚ(√5)` and swapping the two chiralities at the inert
ones. -/
@[blueprint "thm:rh-gluedgenus-frob-golden"]
theorem frob_golden {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {x : K} (hx : x ^ 2 = x + 1) :
    ((p % 5 = 1 ∨ p % 5 = 4) → x ^ p = x) ∧ ((p % 5 = 2 ∨ p % 5 = 3) → x ^ p = 1 - x) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_frob_golden.solution

end

end RH.GluedGenus
