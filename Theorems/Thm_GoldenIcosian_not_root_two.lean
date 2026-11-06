-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.not_root_two
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_not_root_two
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs

namespace GoldenIcosian

section

/-- `X² = X + 1` has no root in `ZMod 2`. -/
@[blueprint "thm:goldenicosian-not-root-two"]
theorem not_root_two : ¬ ∃ x : ZMod 2, x ^ 2 = x + 1 := by p2m_exact_reverting @P2MW.S_GoldenIcosian_not_root_two.solution

end

end GoldenIcosian
