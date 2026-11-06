-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.Uset_star_closed
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_Uset_star_closed
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace GoldenIcosian

section

/-- `star x ∈ Uset t` for every `x ∈ Uset t`. -/
@[blueprint "thm:goldenicosian-uset-star-closed"]
theorem Uset_star_closed (t : ℝ) : ∀ x ∈ Uset t, star x ∈ Uset t := by p2m_exact_reverting @P2MW.S_GoldenIcosian_Uset_star_closed.solution

end

end GoldenIcosian
