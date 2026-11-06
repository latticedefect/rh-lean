-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean@1fa2b209 (whole file; commit 1fa2b209, the 120 unit icosians as a finite subgroup of H, E8 twist trace (canonical; IcosianData is its first 46 lines, left out)) :: GoldenIcosian.Uset_phi_group
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean; laid out at the pin as module Plans.Oct31.IcosianGroup = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_Uset_phi_group
import Definitions.Def_RH_Lattice_IcosianGroup
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.Real.GoldenRatio

namespace GoldenIcosian

section

open Real in
/-- `Uset goldenRatio` contains `1`, is closed under `*` and `star`, consists of quaternions of norm squared 1, and has `ncard = 120`. -/
@[blueprint "thm:goldenicosian-uset-phi-group"]
theorem Uset_phi_group :
    (1 : Quaternion ℝ) ∈ Uset goldenRatio ∧ (∀ x ∈ Uset goldenRatio, ∀ y ∈ Uset goldenRatio, x * y ∈ Uset goldenRatio)
    ∧ (∀ x ∈ Uset goldenRatio, star x ∈ Uset goldenRatio)
    ∧ (∀ x ∈ Uset goldenRatio, Quaternion.normSq x = 1) ∧ (Uset goldenRatio).ncard = 120 := by p2m_exact_reverting @P2MW.S_GoldenIcosian_Uset_phi_group.solution

end

end GoldenIcosian
