-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.m_dot_mulVec
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_m_dot_mulVec
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If `B` has row sums `μ` and `m i * B i j = m j * B j i`, then `m ⬝ᵥ (B *ᵥ D) = μ * (m ⬝ᵥ D)`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — pencil Hodge form from the Ramanujan bound. -/
@[blueprint "thm:rh-estower-m-dot-mulvec"]
theorem m_dot_mulVec (m : ι → ℝ) (B : Matrix ι ι ℝ) (μ : ℝ) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) (D : ι → ℝ) : m ⬝ᵥ (B *ᵥ D) = μ * (m ⬝ᵥ D) := by p2m_exact_reverting @P2MW.S_RH_EsTower_m_dot_mulVec.solution

end

end RH.EsTower
