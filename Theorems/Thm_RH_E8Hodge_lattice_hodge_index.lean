-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean@c26d2a88 (whole file except the chunks of the pasted duplicates (config spans); commit c26d2a88, the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots) :: RH.Plans.E8Hodge.lattice_hodge_index
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/E8Hodge.lean; laid out at the pin as module Plans.Nov02.E8Hodge = config preamble + lines 1-159, 163-759 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_E8Hodge_lattice_hodge_index
import Definitions.Def_RH_E8Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.E8Hodge

section
open Matrix CartanMatrix

/-- **Hodge index theorem for the rank-10 model** (the full output of `hodge_index_abstract` for `(B, H)`):
`B` is negative semidefinite on `H⊥`, satisfies the Hodge inequality, and every positive-definite subspace has
dimension `≤ 1` while `span {H}` is one. -/
@[blueprint "thm:rh-e8hodge-lattice-hodge-index"]
theorem lattice_hodge_index :
    (∀ D, latB D Hcls = 0 → latB D D ≤ 0) ∧ (∀ D, latB D D * latB Hcls Hcls ≤ latB D Hcls ^ 2) ∧
      (∀ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) ∧ Module.finrank ℝ W = 1) := by p2m_exact_reverting @P2MW.S_RH_E8Hodge_lattice_hodge_index.solution

end

end RH.E8Hodge
