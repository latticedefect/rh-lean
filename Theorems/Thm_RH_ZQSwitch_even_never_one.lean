-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.even_never_one
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_even_never_one
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Logic.Relation

namespace RH.ZQSwitch

section

/-- From an even total no chain of steps reaches total 1: the parity obstruction of the switch. -/
@[blueprint "thm:rh-zqswitch-even-never-one"]
theorem even_never_one (p m q r : ℕ) (h : (p + m) % 2 = 0)
    (hr : Relation.ReflTransGen Step (p, m) (q, r)) : q + r ≠ 1 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_even_never_one.solution

end

end RH.ZQSwitch
