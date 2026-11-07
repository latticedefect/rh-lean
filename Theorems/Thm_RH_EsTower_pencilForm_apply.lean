-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.pencilForm_apply
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_pencilForm_apply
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `pencilForm m b B v w = (m ⬝ᵥ v) * (m ⬝ᵥ w) - b ^ 2 * ∑ i, m i * v i * w i + ∑ i, m i * (B *ᵥ v) i * (B *ᵥ w) i`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — pencil Hodge form from the Ramanujan bound. -/
@[blueprint "thm:rh-estower-pencilform-apply"]
theorem pencilForm_apply (m : ι → ℝ) (b : ℝ) (B : Matrix ι ι ℝ) (v w : ι → ℝ) :
    pencilForm m b B v w = (m ⬝ᵥ v) * (m ⬝ᵥ w) - b ^ 2 * ∑ i, m i * v i * w i
      + ∑ i, m i * (B *ᵥ v) i * (B *ᵥ w) i := by p2m_exact_reverting @P2MW.S_RH_EsTower_pencilForm_apply.solution

end

end RH.EsTower
