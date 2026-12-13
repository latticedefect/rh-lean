-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.e8_inner_values
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_e8_inner_values
import Definitions.Def_U64_Designs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.SetLike.Basic

namespace RH.GluedGenus

section
open Finset

/-- From every root the other roots sit at `⟨x,y⟩ = 2, 1, 0, −1, −2` (doubled: `8, 4, 0, −4, −8`), 1, 56, 126, 56, 1 of
them. Kernel enumeration. -/
@[blueprint "thm:rh-gluedgenus-e8-inner-values"]
theorem e8_inner_values : ∀ x ∈ e8RootsDbl, ∀ y ∈ e8RootsDbl,
    (∑ i, x i * y i) ∈ ({8, 4, 0, -4, -8} : Finset ℤ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_e8_inner_values.solution

end

end RH.GluedGenus
