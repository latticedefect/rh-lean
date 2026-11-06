-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.cusp_bound
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_cusp_bound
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

/-- If a real symmetric matrix $A$ has $As=\mu s$ and every eigenvalue with an eigenvector orthogonal to $s$ has absolute value at most $b$, then for $z\perp s$ we get $\|Az\|^2\le b^2\|z\|^2$ and $|z\cdot Az|\le b\|z\|^2$. Proof path: ramanujan chain — spectral: eigenvalues on s-perp in [-b,b] bound the form / norm -/
@[blueprint "thm:rh-estower-cusp-bound"]
theorem cusp_bound (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (s : ι → ℝ) (μ : ℝ) (hs : A *ᵥ s = μ • s) (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → s ⬝ᵥ v = 0 → A *ᵥ v = ν • v → abs ν ≤ b)
    (z : ι → ℝ) (hz : s ⬝ᵥ z = 0) :
    (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ b ^ 2 * (z ⬝ᵥ z) ∧ abs (z ⬝ᵥ (A *ᵥ z)) ≤ b * (z ⬝ᵥ z) := by p2m_exact_reverting @P2MW.S_RH_EsTower_cusp_bound.solution

end

end RH.EsTower
