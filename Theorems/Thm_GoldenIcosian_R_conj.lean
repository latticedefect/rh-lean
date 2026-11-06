-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.R_conj
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_R_conj
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

namespace GoldenIcosian

section

/-- `R t p.conj = star (R t p)`. -/
@[blueprint "thm:goldenicosian-r-conj"]
theorem R_conj (t : ℝ) (p : Q8) : R t p.conj = star (R t p) := by p2m_exact_reverting @P2MW.S_GoldenIcosian_R_conj.solution

end

end GoldenIcosian
