-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Intertwiner) :: RH.GluedGenus.conjE_surjective
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean; laid out at the pin as module Plans.Dec12.Intertwiner = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_conjE_surjective
import Definitions.Def_U64_UnitaryTransfer
import Definitions.Def_U65_Intertwiner
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup

namespace RH.GluedGenus

section
variable {n ℓ D : ℕ} [Fact ℓ.Prime]

@[blueprint "thm:rh-gluedgenus-conje-surjective"]
theorem conjE_surjective (hD : 0 < D) (g0 : Field.absoluteGaloisGroup ℚ) : Function.Surjective (conjE hD g0) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_conjE_surjective.solution

end

end RH.GluedGenus
