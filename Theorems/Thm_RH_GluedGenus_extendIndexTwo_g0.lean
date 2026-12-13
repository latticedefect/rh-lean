-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo) :: RH.GluedGenus.extendIndexTwo_g0
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean; laid out at the pin as module Plans.Dec12.IndexTwo = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_extendIndexTwo_g0
import Definitions.Def_U64_IndexTwo
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Index

namespace RH.GluedGenus

section
open scoped Classical
variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]

/-- The extension sends `g₀` to `B`. -/
@[blueprint "thm:rh-gluedgenus-extendindextwo-g0"]
theorem extendIndexTwo_g0 (hH : H.index = 2) {g0 : G} (hg0 : g0 ∉ H) (ρ : H →* M) (B : M) hconj hsq :
    extendIndexTwo hH hg0 ρ B hconj hsq g0 = B := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_extendIndexTwo_g0.solution

end

end RH.GluedGenus
