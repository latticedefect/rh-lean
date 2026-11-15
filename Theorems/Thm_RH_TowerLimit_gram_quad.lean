-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit) :: RH.TowerLimit.gram_quad
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean; laid out at the pin as module Plans.Nov07.TowerLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TowerLimit_gram_quad
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.TowerLimit

section
open Matrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The quadratic form of the Gram matrix `[-Φ(vᵢ, vⱼ)]` at `c` is `-Φ(Σ cₖ vₖ, Σ cₖ vₖ)`. -/
@[blueprint "thm:rh-towerlimit-gram-quad"]
lemma gram_quad {m : ℕ} (Φ : LinearMap.BilinForm ℝ V) (v : Fin m → V) (c : Fin m → ℝ) :
    c ⬝ᵥ ((Matrix.of fun i j => -Φ (v i) (v j)) *ᵥ c) = -Φ (∑ k, c k • v k) (∑ k, c k • v k) := by p2m_exact_reverting @P2MW.S_RH_TowerLimit_gram_quad.solution

end

end RH.TowerLimit
