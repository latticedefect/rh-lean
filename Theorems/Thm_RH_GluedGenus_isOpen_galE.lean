-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo) :: RH.GluedGenus.isOpen_galE
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean; laid out at the pin as module Plans.Dec12.IndexTwo = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isOpen_galE
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Topology.Defs.Basic

namespace RH.GluedGenus

section
open scoped Classical

/-- `Gal(ℚ̄/ℚ(√-D))` is open in `Gal(ℚ̄/ℚ)` (the stabilizer of an algebraic element). -/
@[blueprint "thm:rh-gluedgenus-isopen-gale"]
theorem isOpen_galE (D : ℕ) : IsOpen (galE D : Set (Field.absoluteGaloisGroup ℚ)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isOpen_galE.solution

end

end RH.GluedGenus
