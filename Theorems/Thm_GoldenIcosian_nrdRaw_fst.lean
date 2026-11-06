-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.nrdRaw_fst
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_nrdRaw_fst
import Definitions.Def_RH_Lattice_IcosianGroup

namespace GoldenIcosian

section

/-- `p.nrdRaw.1 = e8norm p` for `p : Q8`. -/
@[blueprint "thm:goldenicosian-nrdraw-fst"]
theorem nrdRaw_fst (p : Q8) : p.nrdRaw.1 = e8norm p := by p2m_exact_reverting @P2MW.S_GoldenIcosian_nrdRaw_fst.solution

end

end GoldenIcosian
