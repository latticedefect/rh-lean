-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.diagRep_apply
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_diagRep_apply
import Definitions.Def_U64_Rank16Reduction
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Rank16Holonomy

section

@[blueprint "thm:rh-rank16holonomy-diagrep-apply"]
theorem diagRep_apply {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι] (χ : G →* Kˣ)
    (e : ι → ℕ) (σ : G) : diagRep χ e σ = Matrix.diagonal fun i => (χ σ : K) ^ (e i) := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_diagRep_apply.solution

end

end RH.Rank16Holonomy
