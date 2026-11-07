-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.hyp_isotropic_axis
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_hyp_isotropic_axis
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init

namespace RH.ZQSwitch

section

/-- Over a field with `2 ≠ 0`, an isotropic vector of the hyperbolic form lies on an axis: `v.1 = 0 ∨ v.2 = 0`. -/
@[blueprint "thm:rh-zqswitch-hyp-isotropic-axis"]
theorem hyp_isotropic_axis {K : Type*} [Field K] [NeZero (2:K)] (v : K × K)
    (hiso : hypB v v = 0) : v.1 = 0 ∨ v.2 = 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_hyp_isotropic_axis.solution

end

end RH.ZQSwitch
