-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.sum_comp_of_mem
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_sum_comp_of_mem
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic

namespace RH.GluedGenus

section
open Finset

/-- A sum over a finite set through a function taking values in `V` is the sum over `V` of the fibre sizes. -/
@[blueprint "thm:rh-gluedgenus-sum-comp-of-mem"]
theorem sum_comp_of_mem {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℤ) (F : ℤ → ℚ) (V : Finset ℤ)
    (hV : ∀ a ∈ s, g a ∈ V) : ∑ a ∈ s, F (g a) = ∑ v ∈ V, ((s.filter (g · = v)).card : ℚ) * F v := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_sum_comp_of_mem.solution

end

end RH.GluedGenus
