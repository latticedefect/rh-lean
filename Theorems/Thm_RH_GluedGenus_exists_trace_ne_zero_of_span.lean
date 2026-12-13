-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.exists_trace_ne_zero_of_span
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_trace_ne_zero_of_span
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic
import Mathlib.Order.Notation

namespace RH.GluedGenus

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : Type} [Fintype n]

omit [CharZero k] [IsAlgClosed k] in
/-- If the image of a subgroup `K` under `r` spans all matrices, then for every `x` some `x κ` with `κ ∈ K` has nonzero
trace: otherwise `tr (r(x) · Y) = 0` for every matrix `Y`, so `r(x) = 0`. -/
@[blueprint "thm:rh-gluedgenus-exists-trace-ne-zero-of-span"]
theorem exists_trace_ne_zero_of_span [Nonempty n] {G : Type} [Group G] (r : G →* Matrix.GeneralLinearGroup n k)
    (K : Subgroup G) (hirr : Submodule.span k (Set.range fun κ : K => (r κ : Matrix n n k)) = ⊤) (x : G) :
    ∃ κ : K, (r (x * κ) : Matrix n n k).trace ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_trace_ne_zero_of_span.solution

end

end RH.GluedGenus
