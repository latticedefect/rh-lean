import ClockAlgebra

/-! Universal coordinate support forced by each nontrivial linked CM sign.
The constants in the explicit linear-combination proofs are checked by Lean.
No external matrix or rank certificate is a mathematical premise. -/
namespace DesertOctavian.V205
noncomputable section

def coord (i : Fin 8) : VecR := fun j => if j = i then 1 else 0

def cmEntry (f : VecR → ℝ) (x : VecR) (i j : Fin 8) : ℝ :=
  (f (star x (coord i + coord j)) - f (star x (coord i)) -
    f (star x (coord j))) / 2

theorem star_coord_0 (x : VecR) : star x (coord 0) =
    ![(1) * x 0, (1) * x 1, (1) * x 2, (1) * x 3, (1) * x 4, (1) * x 5, (1) * x 6, (1) * x 7] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem entry_cm2_0_0 (x : VecR) : cmEntry cm2 x 0 0 =
    (2) * x 0 * x 1 + (6) * x 2 * x 3 + (2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  ring

end
end DesertOctavian.V205
