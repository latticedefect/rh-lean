-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.R_imI
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_R_imI
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

namespace GoldenIcosian

section

/-- For `t : ℝ` and `p : Q8`, `(R t p).imI = cv t p.x1`. -/
@[blueprint "thm:goldenicosian-r-imi"]
theorem R_imI (t : ℝ) (p : Q8) : (R t p).imI = cv t p.x1 := by p2m_exact_reverting @P2MW.S_GoldenIcosian_R_imI.solution

end

end GoldenIcosian
