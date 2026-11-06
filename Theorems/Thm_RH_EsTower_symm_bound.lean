-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.symm_bound
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_symm_bound
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A symmetric operator on a finite-dimensional real inner-product space whose eigenvalues all lie in $[-b,b]$ satisfies $\|Tz\|^2\le b^2\|z\|^2$ and $|\langle z,Tz\rangle|\le b\|z\|^2$. Proof path: ramanujan chain — spectral: eigenvalues on s-perp in [-b,b] bound the form / norm -/
@[blueprint "thm:rh-estower-symm-bound"]
theorem symm_bound (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (b : ℝ)
    (hb : ∀ ν : ℝ, Module.End.HasEigenvalue T ν → abs ν ≤ b) (z : E) :
    ‖T z‖ ^ 2 ≤ b ^ 2 * ‖z‖ ^ 2 ∧ abs (inner ℝ (z) (T z)) ≤ b * ‖z‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_EsTower_symm_bound.solution

end

end RH.EsTower
