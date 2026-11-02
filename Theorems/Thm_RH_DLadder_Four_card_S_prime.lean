-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean@bd7a14c3 (whole file except the chunks of the pasted duplicates (config spans); commit bd7a14c3, Jacobi four squares and the D = 4 rung) :: RH.Plans.DLadder.Four.card_S_prime
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean; laid out at the pin as module Plans.Nov02.DLadderFour = config preamble + lines 1-1587, 1618-1618, 1624-1624, 1642-1642, 1659-1659, 1688-1694, 1697-1707, 1709-1779, 1786-1833, 1837-1863, 1868-1868, 1873-1873, 1883-1883, 1886-1949, 1957-1962, 1968-2491 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Four_card_S_prime
import Definitions.Def_RH_DLadderFour
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic

namespace RH.DLadder.Four

section
open Quaternion
variable {p : ℕ} [hpf : Fact p.Prime]
variable (h2 : (2 : ZMod p) ≠ 0) (σ τ : ZMod p) (hst : σ ^ 2 + τ ^ 2 = -1)

include h2 hst in
/-- **`#S(p) = 24 (p + 1)` for an odd prime `p`**: the `p + 1` points of `ℙ¹(𝔽_p)` index the `p + 1` left
ideals of norm `p`, each with `24` generators. -/
@[blueprint "thm:rh-dladder-four-card-s-prime"]
theorem card_S_prime : (S p).card = 24 * (p + 1) := by p2m_exact_reverting @P2MW.S_RH_DLadder_Four_card_S_prime.solution

end

end RH.DLadder.Four
