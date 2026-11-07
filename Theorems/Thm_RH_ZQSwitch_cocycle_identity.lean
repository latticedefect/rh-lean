-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.cocycle_identity
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_cocycle_identity
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs

namespace RH.ZQSwitch

section

/-- The cocycle identity: if `b` is a 1-cocycle (`b (g * h) = b g + g • b h`) and a central `z` acts as the scalar `c`, then `(c - 1) • b g = g • b z - b z` for every `g`. -/
@[blueprint "thm:rh-zqswitch-cocycle-identity"]
theorem cocycle_identity {G R A : Type*} [Group G] [Field R] [AddCommGroup A] [Module R A]
    [DistribMulAction G A]
    (b : G → A) (hb : ∀ g h, b (g * h) = b g + g • b h)
    (z : G) (hz : ∀ g, z * g = g * z) (c : R) (hc : ∀ a : A, z • a = c • a) (g : G) :
    (c - 1) • b g = g • b z - b z := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_cocycle_identity.solution

end

end RH.ZQSwitch
