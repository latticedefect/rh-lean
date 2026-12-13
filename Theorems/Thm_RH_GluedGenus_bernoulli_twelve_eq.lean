-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.bernoulli_twelve_eq
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_bernoulli_twelve_eq
import Mathlib.NumberTheory.Bernoulli

namespace RH.GluedGenus

section

@[blueprint "thm:rh-gluedgenus-bernoulli-twelve-eq"]
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_bernoulli_twelve_eq.solution

end

end RH.GluedGenus
