import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Born conservation — unitary preserves transition probabilities

Ported from `Framework/QuantumMechanics/BornRule.lean` (Ch11 §11.2.3).
For any finite unitary `U`, `∑ⱼ ‖U j i‖² = 1`. The framework's step:
Eichler ⟹ U_p unitary ⟹ Born conservation ⟹ (with convergence) ⟹
limit unitary ⟹ Stone ⟹ self-adjoint ⟹ real spectrum ⟹ RH.
-/

namespace RiemannHypothesis.BornConservation

open Matrix Complex BigOperators

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem born_conservation (U : Matrix d d ℂ) (hU : Uᴴ * U = 1) (i : d) :
    ∑ j, Complex.normSq (U j i) = 1 := by
  have hii := congrFun (congrFun hU i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  simp only [Matrix.conjTranspose_apply] at hii
  have step : ∀ j, star (U j i) * U j i = ((Complex.normSq (U j i) : ℝ) : ℂ) := by
    intro j; rw [mul_comm]; exact Complex.mul_conj (U j i)
  rw [Finset.sum_congr rfl (fun j _ => step j), ← Complex.ofReal_sum] at hii
  exact_mod_cast hii

end RiemannHypothesis.BornConservation
