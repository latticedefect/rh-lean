-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.isTraceNondeg_of_span_top'
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isTraceNondeg_of_span_top'
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic
import Mathlib.Order.Notation

namespace RH.GluedGenus

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : Type} [Fintype n]

omit [CharZero k] [IsAlgClosed k] in
/-- An irreducible representation (its image spans all matrices) has non-degenerate trace form. -/
@[blueprint "thm:rh-gluedgenus-istracenondeg-of-span-top"]
theorem isTraceNondeg_of_span_top' {G : Type} [Group G] {r : G →* Matrix.GeneralLinearGroup n k}
    (hirr : Submodule.span k (Set.range fun g => (r g : Matrix n n k)) = ⊤) : IsTraceNondeg r := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isTraceNondeg_of_span_top'.solution

end

end RH.GluedGenus
