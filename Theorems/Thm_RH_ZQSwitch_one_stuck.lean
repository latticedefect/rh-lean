-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.one_stuck
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_one_stuck
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra

namespace RH.ZQSwitch

section

/-- No step leaves a total of 1: the terminal class is final. -/
@[blueprint "thm:rh-zqswitch-one-stuck"]
theorem one_stuck (q r s t : ℕ) (h : q + r = 1) : ¬ Step (q, r) (s, t) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_one_stuck.solution

end

end RH.ZQSwitch
