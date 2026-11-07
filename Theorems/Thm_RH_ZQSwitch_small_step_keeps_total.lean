-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.small_step_keeps_total
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_small_step_keeps_total
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra

namespace RH.ZQSwitch

section

/-- A step from total 2 keeps total 2: the even class has no way down. -/
@[blueprint "thm:rh-zqswitch-small-step-keeps-total"]
theorem small_step_keeps_total {a b : ℕ × ℕ} (h : Step a b) (h2 : a.1 + a.2 = 2) :
    b.1 + b.2 = 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_small_step_keeps_total.solution

end

end RH.ZQSwitch
