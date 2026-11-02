-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean@bd7a14c3 (whole file except the chunks of the pasted duplicates (config spans); commit bd7a14c3, Jacobi four squares and the D = 4 rung) :: RH.Plans.DLadder.Four.jacobi_four_squares
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadderFour.lean; laid out at the pin as module Plans.Nov02.DLadderFour = config preamble + lines 1-1587, 1618-1618, 1624-1624, 1642-1642, 1659-1659, 1688-1694, 1697-1707, 1709-1779, 1786-1833, 1837-1863, 1868-1868, 1873-1873, 1883-1883, 1886-1949, 1957-1962, 1968-2491 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_Four_jacobi_four_squares
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Finset.Filter
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.DLadder.Four

section
open Quaternion

/-- **Jacobi's four-square theorem.** For `n ≥ 1`,
`#{(a,b,c,d) ∈ ℤ⁴ : a² + b² + c² + d² = n} = 8 ∑_{d | n, 4 ∤ d} d`. -/
@[blueprint "thm:rh-dladder-four-jacobi-four-squares"]
theorem jacobi_four_squares (n : ℕ) (hn : 0 < n) :
    Nat.card {v : ℤ × ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = (n : ℤ)} =
      8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d := by p2m_exact_reverting @P2MW.S_RH_DLadder_Four_jacobi_four_squares.solution

end

end RH.DLadder.Four
