-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.units_word
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_units_word
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic

namespace GoldenIcosian

section

/-- For `t` with `t ^ 2 = t + 1`, every `u ∈ units` has `R t u = wordR t w` for some word `w`. -/
@[blueprint "thm:goldenicosian-units-word"]
theorem units_word (t : ℝ) (ht : t ^ 2 = t + 1) : ∀ u ∈ units, ∃ w : List Nat, R t u = wordR t w := by p2m_exact_reverting @P2MW.S_GoldenIcosian_units_word.solution

end

end GoldenIcosian
