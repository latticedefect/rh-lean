-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo) :: RH.GluedGenus.index_galE
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean; laid out at the pin as module Plans.Dec12.IndexTwo = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_index_galE
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.GroupTheory.Index

namespace RH.GluedGenus

section
open scoped Classical

/-- `Gal(ℚ̄/ℚ(√-D))` has index 2 in `Gal(ℚ̄/ℚ)` for `D > 0`. -/
@[blueprint "thm:rh-gluedgenus-index-gale"]
theorem index_galE {D : ℕ} (hD : 0 < D) : (galE D).index = 2 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_index_galE.solution

end

end RH.GluedGenus
