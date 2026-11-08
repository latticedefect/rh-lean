import CountEvaluation
namespace DesertOctavian.V201
open scoped BigOperators

def scalarBlock (p z : ℤ) : ℕ :=
  countWhere p 7 (24-squareNat z) (fun D =>
    decide ((∑ i : Fin 8, Fin.cons z D i) % 4 = 0) &&
      decide (scalarFrame (Fin.cons z D)))

theorem scalarCount_three_blocks : scalarCount 3 =
    (scalarBlock 0 (-4)+(scalarBlock 0 (-2)+(scalarBlock 0 0+
      (scalarBlock 0 2+(scalarBlock 0 4+0))))) +
    (scalarBlock 1 (-3)+(scalarBlock 1 (-1)+(scalarBlock 1 1+(scalarBlock 1 3+0)))) := by
  rw [scalarCount_eval]
  rfl

end DesertOctavian.V201
