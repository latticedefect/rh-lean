-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.Uset_mul_closed
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_Uset_mul_closed
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace GoldenIcosian

section

/-- For t satisfying $t^2=t+1$, the set of 120 icosian quaternions is closed under multiplication. -/
@[blueprint "thm:goldenicosian-uset-mul-closed"]
theorem Uset_mul_closed (t : ℝ) (ht : t ^ 2 = t + 1) : ∀ x ∈ Uset t, ∀ y ∈ Uset t, x * y ∈ Uset t := by p2m_exact_reverting @P2MW.S_GoldenIcosian_Uset_mul_closed.solution

end

end GoldenIcosian
