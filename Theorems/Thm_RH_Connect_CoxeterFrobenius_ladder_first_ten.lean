-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean@3fa75e06 (whole file; commit 3fa75e06, recomputed E197 traces) :: RH.Connect.CoxeterFrobenius.ladder_first_ten
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean; laid out at the pin as module Plans.Nov01.CoxeterFrobenius = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_CoxeterFrobenius_ladder_first_ten
import Definitions.Def_RH_Lattice_CoxeterFrobenius
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs

namespace RH.Connect.CoxeterFrobenius

section

/-- Among the first ten primes, the squared trace lies in {0, p, 2p, 3p} only at p = 2, 3, 5, and the order-5 equation never holds. -/
@[blueprint "thm:rh-connect-coxeterfrobenius-ladder-first-ten"]
theorem ladder_first_ten :
    (List.zip aE197 coxeterPrimes).map (fun ap : ℤ × ℤ => decide (ap.1 ^ 2 = 0 ∨ ap.1 ^ 2 = ap.2 ∨ ap.1 ^ 2 = 2 * ap.2 ∨
      ap.1 ^ 2 = 3 * ap.2)) = [true, true, true, false, false, false, false, false, false, false] ∧
    (List.zip aE197 coxeterPrimes).all (fun ap : ℤ × ℤ => decide (ap.1 ^ 4 - 3 * ap.2 * ap.1 ^ 2 + ap.2 ^ 2 ≠ 0)) = true := by p2m_exact_reverting @P2MW.S_RH_Connect_CoxeterFrobenius_ladder_first_ten.solution

end

end RH.Connect.CoxeterFrobenius
