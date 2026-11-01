-- GENERATED statement from intake/raw/plans_2026-11-01/evenground/EvenGround.lean@5ee6789 (whole file; namespace RH.Thesis.EvenGround) :: RH.Thesis.EvenGround.minimiser_eigen
-- (intake copy intake/raw/plans_2026-11-01/evenground/EvenGround.lean; laid out at the pin as module Plans.Nov01.EvenGround = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit20 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_EvenGround_minimiser_eigen
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.EvenGround

section
open Matrix BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

@[blueprint "thm:thesis-evenground-minimiser-eigen"]
theorem minimiser_eigen (A : Matrix n n ℝ) (hsym : Aᵀ = A) (lam : ℝ)
    (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w)) {x : n → ℝ}
    (hx : x ⬝ᵥ (A *ᵥ x) = lam * (x ⬝ᵥ x)) : A *ᵥ x = lam • x := by p2m_exact_reverting @P2MW.S_RH_Thesis_EvenGround_minimiser_eigen.solution

end

end RH.Thesis.EvenGround
