-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.trace_fromBlocks_eq
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_trace_fromBlocks_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.Rank16Holonomy

section

/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
@[blueprint "thm:rh-rank16holonomy-trace-fromblocks-eq"]
theorem trace_fromBlocks_eq {R m n : Type*} [AddCommMonoid R] [Fintype m] [Fintype n] (A : Matrix m m R)
    (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_trace_fromBlocks_eq.solution

end

end RH.Rank16Holonomy
