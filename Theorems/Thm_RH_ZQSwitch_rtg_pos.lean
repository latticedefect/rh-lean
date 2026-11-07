-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.rtg_pos
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_rtg_pos
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Logic.Relation

namespace RH.ZQSwitch

section

/-- Any chain of steps from a positive total keeps the total positive. -/
@[blueprint "thm:rh-zqswitch-rtg-pos"]
theorem rtg_pos {a b : ℕ × ℕ} (h : Relation.ReflTransGen Step a b) (ha : 1 ≤ a.1 + a.2) :
    1 ≤ b.1 + b.2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_rtg_pos.solution

end

end RH.ZQSwitch
