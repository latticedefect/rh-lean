-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean@3fa75e06 (whole file; commit 3fa75e06, recomputed E197 traces) :: RH.Connect.CoxeterFrobenius.coxeter_pair_products
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean; laid out at the pin as module Plans.Nov01.CoxeterFrobenius = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_CoxeterFrobenius_coxeter_pair_products
import Definitions.Def_RH_Lattice_CoxeterFrobenius

namespace RH.Connect.CoxeterFrobenius

section

/-- With the trace list aE197 at primes 2 to 29, the products pairing p with 30-p (1 with 29, 7 with 23, 11 with 19, 13 with 17) are 7, 9, -12, 16. -/
@[blueprint "thm:rh-connect-coxeterfrobenius-coxeter-pair-products"]
theorem coxeter_pair_products :
    [(1 : ℤ) * aE197[9]!, aE197[3]! * aE197[8]!, aE197[4]! * aE197[7]!, aE197[5]! * aE197[6]!] = [7, 9, -12, 16] := by p2m_exact_reverting @P2MW.S_RH_Connect_CoxeterFrobenius_coxeter_pair_products.solution

end

end RH.Connect.CoxeterFrobenius
