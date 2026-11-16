-- VENDORED from intake/raw/plans_2026-10-30/window_doors/Lucas.lean@efba0524 (whole file, sealed as it is; source sha256 516dc6e306d7c9c643c8fc140d140122029071716a6935dd1e8662ba1685be41): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.LinearAlgebra.Matrix.Trace

open Polynomial

/-- Lucas numbers. -/
def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas (n + 1) + lucas n

theorem lucas_eq_dickson (k : ℕ) :
    lucas k = Polynomial.eval (1 : ℤ) (Polynomial.dickson 1 (-1 : ℤ) k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucas, dickson_zero]
  | one => simp [lucas, dickson_one]
  | more n ih1 ih2 =>
    rw [lucas, dickson_add_two]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    rw [← ih1, ← ih2]
    ring

theorem golden_char :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = !![1, 1; 1, 0] + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem golden_pow_add_two (k : ℕ) :
    (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 2)
      = (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ (k + 1)
        + (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ k := by
  rw [pow_add, golden_char, mul_add, mul_one, pow_succ]

theorem trace_golden_pow (k : ℕ) :
    ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ k).trace = lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucas]
  | one => simp [lucas, Matrix.trace_fin_two]
  | more n ih1 ih2 =>
    rw [golden_pow_add_two, Matrix.trace_add, ih1, ih2, lucas]

theorem lucas_eq_trace_frobenius_form (k : ℕ) :
    lucas k = Polynomial.eval 1 (Polynomial.dickson 1 (-1 : ℤ) k) :=
  lucas_eq_dickson k

#print axioms lucas_eq_dickson
#print axioms trace_golden_pow
#print axioms lucas_eq_trace_frobenius_form
#print axioms golden_char
