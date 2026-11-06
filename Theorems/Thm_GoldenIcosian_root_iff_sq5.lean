-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.root_iff_sq5
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_root_iff_sq5
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic

namespace GoldenIcosian

section

/-- For an odd prime q, the equation $x^2=x+1$ has a solution mod q exactly when 5 is a square mod q. -/
@[blueprint "thm:goldenicosian-root-iff-sq5"]
theorem root_iff_sq5 (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    (∃ x : ZMod q, x ^ 2 = x + 1) ↔ IsSquare (5 : ZMod q) := by p2m_exact_reverting @P2MW.S_GoldenIcosian_root_iff_sq5.solution

end

end GoldenIcosian
