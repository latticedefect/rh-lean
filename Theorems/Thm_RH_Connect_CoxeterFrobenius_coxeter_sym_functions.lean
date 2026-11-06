-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean@3fa75e06 (whole file; commit 3fa75e06, recomputed E197 traces) :: RH.Connect.CoxeterFrobenius.coxeter_sym_functions
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean; laid out at the pin as module Plans.Nov01.CoxeterFrobenius = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_CoxeterFrobenius_coxeter_sym_functions

namespace RH.Connect.CoxeterFrobenius

section

/-- `9 + (-12) + 16 = 13`, `9*(-12) + 9*16 + (-12)*16 = -156` and `9*(-12)*16 = -1728` in `ℤ`. -/
@[blueprint "thm:rh-connect-coxeterfrobenius-coxeter-sym-functions"]
theorem coxeter_sym_functions :
    (9 + (-12) + 16 = (13 : ℤ)) ∧ (9 * (-12) + 9 * 16 + (-12) * 16 = (-156 : ℤ)) ∧ (9 * (-12) * 16 = (-1728 : ℤ)) := by p2m_exact_reverting @P2MW.S_RH_Connect_CoxeterFrobenius_coxeter_sym_functions.solution

end

end RH.Connect.CoxeterFrobenius
