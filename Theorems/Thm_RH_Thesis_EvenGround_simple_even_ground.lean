-- GENERATED statement from intake/raw/plans_2026-11-01/evenground/EvenGround.lean@5ee6789 (whole file; namespace RH.Thesis.EvenGround) :: RH.Thesis.EvenGround.simple_even_ground
-- (intake copy intake/raw/plans_2026-11-01/evenground/EvenGround.lean; laid out at the pin as module Plans.Nov01.EvenGround = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit20 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_EvenGround_simple_even_ground
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Thesis.EvenGround

section
open Matrix BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The ground state is simple and even.** -/
@[blueprint "thm:thesis-evenground-simple-even-ground"]
theorem simple_even_ground (A : Matrix n n ℝ) (hsym : Aᵀ = A)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hirr : ∀ S : Finset n, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, A i j < 0)
    (σ : Equiv.Perm n) (hσ : ∀ i, σ (σ i) = i) (hA : ∀ i j, A (σ i) (σ j) = A i j)
    (lam : ℝ) (hmin : ∀ w : n → ℝ, lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w))
    {v : n → ℝ} (hv0 : v ≠ 0) (hv : v ⬝ᵥ (A *ᵥ v) = lam * (v ⬝ᵥ v)) :
    ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ (∀ i, u (σ i) = u i) ∧ u ⬝ᵥ (A *ᵥ u) = lam * (u ⬝ᵥ u) ∧
      ∀ v' : n → ℝ, v' ⬝ᵥ (A *ᵥ v') = lam * (v' ⬝ᵥ v') → ∃ c : ℝ, v' = c • u := by p2m_exact_reverting @P2MW.S_RH_Thesis_EvenGround_simple_even_ground.solution

end

end RH.Thesis.EvenGround
