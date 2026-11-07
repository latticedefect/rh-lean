-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.hodgeLap_negdef
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_hodgeLap_negdef
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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

/-- For positive masses, a mass-self-adjoint $B$ with row sum $\mu$ and mass-orthogonal eigenvalues bounded by $b$, every $D$ with $\sum D_i=0$ satisfies the quantitative Hodge index inequality `hodgeLap m μ B D D ≤ -((μ - b) * ∑ i, D i ^ 2 / m i)`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — level-generic Hodge form J − Lap, whose Hodge hypothesis follows from Perron-Frobenius alone (the hodge field of a cascade level). -/
@[blueprint "thm:rh-estower-hodgelap-negdef"]
theorem hodgeLap_negdef (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (D : ι → ℝ) (hD : ∑ i, D i = 0) : hodgeLap m μ B D D ≤ -((μ - b) * ∑ i, D i ^ 2 / m i) := by p2m_exact_reverting @P2MW.S_RH_EsTower_hodgeLap_negdef.solution

end

end RH.EsTower
