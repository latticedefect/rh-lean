-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.step_parity
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_step_parity
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra

namespace RH.ZQSwitch

section

/-- A step keeps the parity of the total `p + m`. -/
@[blueprint "thm:rh-zqswitch-step-parity"]
theorem step_parity {a b : ℕ × ℕ} (h : Step a b) :
    (b.1 + b.2) % 2 = (a.1 + a.2) % 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_step_parity.solution

end

end RH.ZQSwitch
