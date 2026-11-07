-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.lap_gap
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_lap_gap
import Definitions.Def_RH_Tower_EsTower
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
/-- For positive masses and a mass-self-adjoint matrix $B$ with row sum $\mu$ whose mass-orthogonal eigenvalues are bounded by $b$ in absolute value, every $x$ with $\sum x_i=0$ satisfies $(\mu-b)\sum x_i^2/m_i\le x\cdot \mathrm{lap}\,x$. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — weighted graph Laplacian (mu − B)diag(1/m) is positive semidefinite (Perron-Frobenius) and has a spectral gap. -/
@[blueprint "thm:rh-estower-lap-gap"]
theorem lap_gap (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    (μ - b) * ∑ i, x i ^ 2 / m i ≤ x ⬝ᵥ (lap m μ B *ᵥ x) := by p2m_exact_reverting @P2MW.S_RH_EsTower_lap_gap.solution

end

end RH.EsTower
