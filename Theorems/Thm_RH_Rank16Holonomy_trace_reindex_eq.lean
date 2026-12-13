-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.trace_reindex_eq
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_trace_reindex_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Defs

namespace RH.Rank16Holonomy

section

/-- The trace is invariant under reindexing. -/
@[blueprint "thm:rh-rank16holonomy-trace-reindex-eq"]
theorem trace_reindex_eq {R ι κ : Type*} [AddCommMonoid R] [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι R) : Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_trace_reindex_eq.solution

end

end RH.Rank16Holonomy
