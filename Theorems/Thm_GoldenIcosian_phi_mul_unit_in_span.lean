-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.phi_mul_unit_in_span
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_phi_mul_unit_in_span
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.Real.GoldenRatio

namespace GoldenIcosian

section

open Real in
/-- Multiplying any unit icosian by the golden ratio gives a sum of two unit icosians. -/
@[blueprint "thm:goldenicosian-phi-mul-unit-in-span"]
theorem phi_mul_unit_in_span : ∀ x ∈ Uset goldenRatio, ∃ y ∈ Uset goldenRatio, ∃ z ∈ Uset goldenRatio,
    y + z = goldenRatio • x := by p2m_exact_reverting @P2MW.S_GoldenIcosian_phi_mul_unit_in_span.solution

end

end GoldenIcosian
