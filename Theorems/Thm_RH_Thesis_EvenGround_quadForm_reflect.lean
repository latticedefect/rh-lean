-- GENERATED statement from intake/raw/plans_2026-11-01/evenground/EvenGround.lean@5ee6789 (whole file; namespace RH.Thesis.EvenGround) :: RH.Thesis.EvenGround.quadForm_reflect
-- (intake copy intake/raw/plans_2026-11-01/evenground/EvenGround.lean; laid out at the pin as module Plans.Nov01.EvenGround = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit20 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_EvenGround_quadForm_reflect
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Thesis.EvenGround

section
open Matrix BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

@[blueprint "thm:thesis-evenground-quadform-reflect"]
theorem quadForm_reflect (A : Matrix n n ℝ) (σ : Equiv.Perm n) (hA : ∀ i j, A (σ i) (σ j) = A i j) (v : n → ℝ) :
    (v ∘ σ) ⬝ᵥ (A *ᵥ (v ∘ σ)) = v ⬝ᵥ (A *ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_Thesis_EvenGround_quadForm_reflect.solution

end

end RH.Thesis.EvenGround
