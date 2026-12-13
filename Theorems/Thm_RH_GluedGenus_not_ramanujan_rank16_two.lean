-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GenusHalfStep.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GenusHalfStep) :: RH.GluedGenus.not_ramanujan_rank16_two
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GenusHalfStep.lean; laid out at the pin as module Plans.Dec12.GenusHalfStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_not_ramanujan_rank16_two
import Definitions.Def_U64_GenusHalfStep
import Definitions.Def_U64_LatticeClasses
import Mathlib.Data.Fintype.Basic

namespace RH.GluedGenus

section
open YangMills

/-- The `GL₂` bound of a half-step family fails for the rank-16 genus at 2: on the mass-zero vector `(405, -286)` the
gluing has eigenvalue 1800, and `1800² > 4 · 32894`. The genus is a half-step family whose Ramanujan yardstick is not
`2√q`. -/
@[blueprint "thm:rh-gluedgenus-not-ramanujan-rank16-two"]
theorem not_ramanujan_rank16_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : ¬ (rank16Two nbrOdd).Ramanujan := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_not_ramanujan_rank16_two.solution

end

end RH.GluedGenus
