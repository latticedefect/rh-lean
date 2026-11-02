-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean@bd7a14c3 (whole file except the chunks of the pasted duplicates (config spans); commit bd7a14c3, Jacobi four squares and the D = 4 rung) :: RH.Plans.DLadder.Four.card_S_eq
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean; laid out at the pin as module Plans.Nov02.DLadderFour = config preamble + lines 1-1587, 1618-1618, 1624-1624, 1642-1642, 1659-1659, 1688-1694, 1697-1707, 1709-1779, 1786-1833, 1837-1863, 1868-1868, 1873-1873, 1883-1883, 1886-1949, 1957-1962, 1968-2491 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Four_card_S_eq
import Definitions.Def_RH_DLadderFour
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.DLadder.Four

section
open Quaternion
open ArithmeticFunction

/-- **`#S(n) = 24 · σ(odd part of n)`**: `#{Hurwitz quaternions of norm n} = 24 ∑_{d | n, d odd} d`. -/
@[blueprint "thm:rh-dladder-four-card-s-eq"]
theorem card_S_eq (n : ℕ) (hn : 0 < n) : (S n).card = 24 * Fo n := by p2m_exact_reverting @P2MW.S_RH_DLadder_Four_card_S_eq.solution

end

end RH.DLadder.Four
