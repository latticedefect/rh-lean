-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.cv_mulPhiZ
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_cv_mulPhiZ
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic

namespace GoldenIcosian

section

/-- For `t` with `t ^ 2 = t + 1`, `cv t (mulPhiZ z) = t * cv t z`. -/
@[blueprint "thm:goldenicosian-cv-mulphiz"]
theorem cv_mulPhiZ (t : ℝ) (ht : t ^ 2 = t + 1) (z : Z2) : cv t (mulPhiZ z) = t * cv t z := by p2m_exact_reverting @P2MW.S_GoldenIcosian_cv_mulPhiZ.solution

end

end GoldenIcosian
