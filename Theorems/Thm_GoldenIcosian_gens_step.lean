-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.gens_step
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_gens_step
import Definitions.Def_RH_Lattice_IcosianGroup

namespace GoldenIcosian

section

/-- Left multiplication by each generator sends the listed icosians to listed icosians, with an exactly even raw product. -/
@[blueprint "thm:goldenicosian-gens-step"]
theorem gens_step : ∀ g ∈ gens, ∀ v ∈ units, (g.mulRaw v).half ∈ units ∧ g.mulRaw v = (g.mulRaw v).half.twice := by p2m_exact_reverting @P2MW.S_GoldenIcosian_gens_step.solution

end

end GoldenIcosian
