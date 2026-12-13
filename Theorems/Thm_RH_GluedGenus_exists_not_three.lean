-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.exists_not_three
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_not_three
import Mathlib.Algebra.Group.Defs

namespace RH.GluedGenus

section

/-- **A group is not the union of three index-2 subgroups whose characters multiply to a nontrivial one.**
`P`, `Q`, `R` are memberships in subgroups of index at most 2 (`P (g h) ↔ (P g ↔ P h)`). If each misses some element and
some `s` lies in an even number of them, then some `x` lies in none. On the proof path it produces the element of
`exists_mem_galE_not_mem` from the three moved products. -/
@[blueprint "thm:rh-gluedgenus-exists-not-three"]
theorem exists_not_three {G : Type*} [Group G] (P Q R : G → Prop)
    (hP : ∀ g h, P (g * h) ↔ (P g ↔ P h)) (hQ : ∀ g h, Q (g * h) ↔ (Q g ↔ Q h))
    (hR : ∀ g h, R (g * h) ↔ (R g ↔ R h))
    {a b c s : G} (ha : ¬ P a) (hb : ¬ Q b) (hc : ¬ R c) (hs : ¬ (P s ↔ (Q s ↔ R s))) :
    ∃ x, ¬ P x ∧ ¬ Q x ∧ ¬ R x := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_not_three.solution

end

end RH.GluedGenus
