import FrameTests

namespace DesertOctavian.V201
open scoped BigOperators

/-- Exact recursive filter count; lists need not be materialized to certify it. -/
def countWhere (p : ℤ) : (k b : ℕ) → ((Fin k → ℤ) → Bool) → ℕ
  | 0, b, f => if b = 0 then if f Fin.elim0 then 1 else 0 else 0
  | k+1, b, f => ((headList p b).map (fun z =>
      countWhere p k (b-squareNat z) (fun D => f (Fin.cons z D)))).sum

theorem countWhere_eq (p : ℤ) (k b : ℕ) (f : (Fin k → ℤ) → Bool) :
    countWhere p k b f = ((squareList p k b).filter f).length := by
  induction k generalizing b with
  | zero =>
    by_cases hb : b = 0
    · cases hf : f Fin.elim0 <;> simp [countWhere, squareList, hb, hf]
    · simp [countWhere, squareList, hb]
  | succ k ih =>
    simp only [squareList, List.filter_flatMap, List.length_flatMap, countWhere]
    congr 1
    apply List.map_congr_left
    intro z hz
    rw [List.filter_map, List.length_map]
    simp only [Function.comp_def]
    exact ih _ _

def frameEval (n : ℕ) (f : VecZ → Bool) : ℕ :=
  countWhere 0 8 (8*n) (fun D => decide ((∑ i : Fin 8, D i) % 4 = 0) && f D) +
  countWhere 1 8 (8*n) (fun D => decide ((∑ i : Fin 8, D i) % 4 = 0) && f D)

theorem frameEval_eq (n : ℕ) (f : VecZ → Bool) :
    frameEval n f = ((frameList n).filter f).length := by
  simp only [frameEval, countWhere_eq, frameList, List.filter_append, List.length_append]
  rw [filter_admissible_squareList, filter_admissible_squareList]
  congr 1 <;> congr 1 <;> rw [List.filter_filter] <;> congr 1 <;> funext D <;>
    simp [Bool.and_comm]

theorem transverseCount_eval (n : ℕ) :
    transverseCount n = frameEval n (fun D => decide (transverseFrame D)) :=
  (frameEval_eq _ _).symm

theorem scalarCount_eval (n : ℕ) :
    scalarCount n = frameEval n (fun D => decide (scalarFrame D)) :=
  (frameEval_eq _ _).symm

end DesertOctavian.V201
