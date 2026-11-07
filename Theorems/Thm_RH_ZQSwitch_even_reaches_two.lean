-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.even_reaches_two
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_even_reaches_two
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Logic.Relation

namespace RH.ZQSwitch

section

/-- From any `(p, m)` of even positive total, a chain of steps reaches total 2. -/
@[blueprint "thm:rh-zqswitch-even-reaches-two"]
theorem even_reaches_two (p m : ℕ) (h : (p + m) % 2 = 0) (h1 : 1 ≤ p + m) :
    ∃ q r, Relation.ReflTransGen Step (p, m) (q, r) ∧ q + r = 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_even_reaches_two.solution

end

end RH.ZQSwitch
