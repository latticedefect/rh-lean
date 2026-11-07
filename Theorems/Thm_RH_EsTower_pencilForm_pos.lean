-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.pencilForm_pos
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_pencilForm_pos
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For `Nonempty ι`, positive masses, `B` with row sums `μ` and `b^2 ≤ μ^2`: `0 < pencilForm m b B (fun _ => 1) (fun _ => 1)`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — pencil Hodge form from the Ramanujan bound. -/
@[blueprint "thm:rh-estower-pencilform-pos"]
theorem pencilForm_pos [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ b : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hbμ : b ^ 2 ≤ μ ^ 2) :
    0 < pencilForm m b B (fun _ => 1) (fun _ => 1) := by p2m_exact_reverting @P2MW.S_RH_EsTower_pencilForm_pos.solution

end

end RH.EsTower
