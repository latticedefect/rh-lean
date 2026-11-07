-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.reach_small
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_reach_small
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Logic.Relation

namespace RH.ZQSwitch

section

/-- From any `(p, m)` with total `n ≥ 1`, a chain of steps reaches total 1 or 2 with the parity of `n`. -/
@[blueprint "thm:rh-zqswitch-reach-small"]
theorem reach_small : ∀ n p m : ℕ, p + m = n → 1 ≤ n →
    ∃ q r, Relation.ReflTransGen Step (p, m) (q, r) ∧ (q + r = 1 ∨ q + r = 2) ∧
      (q + r) % 2 = n % 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_reach_small.solution

end

end RH.ZQSwitch
