-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.hodge_index_abstract
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Hodge_hodge_index_abstract
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.E8Hodge

section
open Matrix CartanMatrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Abstract Hodge index theorem.** `B H H > 0` and no positive class in `H⊥` ⟹ `B` is negative semidefinite on
`H⊥`, the Hodge inequality holds, and the maximal dimension of a positive-definite subspace is exactly `1`. -/
@[blueprint "thm:rh-e8hodge-hodge-index-abstract"]
theorem hodge_index_abstract [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V}
    (hsym : ∀ x y, B x y = B y x) (hH : 0 < B H H) (h : ¬ ∃ D : V, B D H = 0 ∧ 0 < B D D) :
    (∀ D, B D H = 0 → B D D ≤ 0) ∧ (∀ D, B D D * B H H ≤ B D H ^ 2) ∧
      (∀ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) ∧ Module.finrank ℝ W = 1) := by p2m_exact_reverting @P2MW.S_RH_E8Hodge_hodge_index_abstract.solution

end

end RH.E8Hodge
