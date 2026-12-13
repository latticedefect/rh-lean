-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.e8_inner_counts
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_e8_inner_counts
import Definitions.Def_U64_Designs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.SetLike.Basic

namespace RH.GluedGenus

section
open Finset

@[blueprint "thm:rh-gluedgenus-e8-inner-counts"]
theorem e8_inner_counts : ∀ x ∈ e8RootsDbl,
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 8).card = 1 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 4).card = 56 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 0).card = 126 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = -4).card = 56 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = -8).card = 1 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_e8_inner_counts.solution

end

end RH.GluedGenus
