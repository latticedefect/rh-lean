-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Chirality.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Chirality) :: RH.GluedGenus.golden_roots
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Chirality.lean; laid out at the pin as module Plans.Dec12.Chirality = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_golden_roots
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GluedGenus

section
open Real

/-- **The two chiralities are the two roots of `x² − x − 1`.** On the proof path they are the two golden numbers that
the Frobenius elements choose between. -/
@[blueprint "thm:rh-gluedgenus-golden-roots"]
theorem golden_roots : goldenRatio ^ 2 - goldenRatio - 1 = 0 ∧ goldenConj ^ 2 - goldenConj - 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_golden_roots.solution

end

end RH.GluedGenus
