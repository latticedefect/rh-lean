-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.range_inf_eq_range_subgroupOf
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_range_inf_eq_range_subgroupOf
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic

namespace RH.GluedGenus

section

/-- The image of `H ∩ H'` under `f` is the image of `H` read inside `H'` (`H.subgroupOf H'`). It lets
`sign_eq_four_fields` take the irreducibility hypothesis in the form `sign_choice_two_fields` asks it. -/
@[blueprint "thm:rh-gluedgenus-range-inf-eq-range-subgroupof"]
theorem range_inf_eq_range_subgroupOf {G α : Type*} [Group G] (f : G → α) (H H' : Subgroup G) :
    Set.range (fun κ : (H ⊓ H' : Subgroup G) => f κ) = Set.range (fun κ : H.subgroupOf H' => f ((κ : H') : G)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_range_inf_eq_range_subgroupOf.solution

end

end RH.GluedGenus
