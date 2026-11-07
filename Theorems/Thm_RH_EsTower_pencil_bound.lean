-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.pencil_bound
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_pencil_bound
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
variable (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i)

include hm hrow hsa in
/-- For positive masses `m`, `B` with row sums `μ` and `m i * B i j = m j * B j i`, if every eigenvalue of `B` with an eigenvector `v` satisfying `m ⬝ᵥ v = 0` has `|ν| ≤ b`, then `∑ i, m i * (B *ᵥ v) i ^ 2 ≤ b ^ 2 * ∑ i, m i * v i ^ 2` for every `v` with `m ⬝ᵥ v = 0`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — pencil Hodge form from the Ramanujan bound. -/
@[blueprint "thm:rh-estower-pencil-bound"]
theorem pencil_bound (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (v : ι → ℝ) (hv : m ⬝ᵥ v = 0) :
    ∑ i, m i * (B *ᵥ v) i ^ 2 ≤ b ^ 2 * ∑ i, m i * v i ^ 2 := by p2m_exact_reverting @P2MW.S_RH_EsTower_pencil_bound.solution

end

end RH.EsTower
