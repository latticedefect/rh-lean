-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.odd_reaches_one
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_odd_reaches_one
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Logic.Relation

namespace RH.ZQSwitch

section

/-- From any `(p, m)` of odd total, a chain of steps reaches total 1, the terminal dimension one. -/
@[blueprint "thm:rh-zqswitch-odd-reaches-one"]
theorem odd_reaches_one (p m : ℕ) (h : (p + m) % 2 = 1) :
    ∃ q r, Relation.ReflTransGen Step (p, m) (q, r) ∧ q + r = 1 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_odd_reaches_one.solution

end

end RH.ZQSwitch
