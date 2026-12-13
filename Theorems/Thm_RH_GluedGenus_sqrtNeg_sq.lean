-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: UnitaryTransfer) :: RH.GluedGenus.sqrtNeg_sq
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/UnitaryTransfer.lean; laid out at the pin as module Plans.Dec12.UnitaryTransfer = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_sqrtNeg_sq
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.GluedGenus

section
open Polynomial

@[blueprint "thm:rh-gluedgenus-sqrtneg-sq"]
theorem sqrtNeg_sq (D : ℕ) : sqrtNeg D ^ 2 = -(D : AlgebraicClosure ℚ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_sqrtNeg_sq.solution

end

end RH.GluedGenus
