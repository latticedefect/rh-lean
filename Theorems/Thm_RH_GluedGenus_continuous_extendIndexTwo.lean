-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo) :: RH.GluedGenus.continuous_extendIndexTwo
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean; laid out at the pin as module Plans.Dec12.IndexTwo = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_continuous_extendIndexTwo
import Definitions.Def_U64_IndexTwo
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced

namespace RH.GluedGenus

section
open scoped Classical
variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]

/-- **Continuity of the extension**, measured through any `φ : M →* N` into a topological monoid: if `H` is open and
`φ ∘ ρ` is continuous, so is `φ ∘ ρ̃`. -/
@[blueprint "thm:rh-gluedgenus-continuous-extendindextwo"]
theorem continuous_extendIndexTwo [TopologicalSpace G] [IsTopologicalGroup G] {N : Type*} [Monoid N]
    [TopologicalSpace N] [ContinuousMul N] (φ : M →* N) (hH : H.index = 2) (hopen : IsOpen (H : Set G)) {g0 : G}
    (hg0 : g0 ∉ H) (ρ : H →* M) (B : M) hconj hsq (hρ : Continuous fun h : H => φ (ρ h)) :
    Continuous fun g => φ (extendIndexTwo hH hg0 ρ B hconj hsq g) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_continuous_extendIndexTwo.solution

end

end RH.GluedGenus
