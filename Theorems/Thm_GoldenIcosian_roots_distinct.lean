-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.roots_distinct
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_roots_distinct
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic

namespace GoldenIcosian

section

/-- For a prime q other than 5, a root x of $x^2=x+1$ mod q differs from the other root $1-x$. -/
@[blueprint "thm:goldenicosian-roots-distinct"]
theorem roots_distinct (q : ℕ) [Fact q.Prime] (hq5 : q ≠ 5) (x : ZMod q)
    (hx : x ^ 2 = x + 1) : x ≠ 1 - x := by p2m_exact_reverting @P2MW.S_GoldenIcosian_roots_distinct.solution

end

end GoldenIcosian
