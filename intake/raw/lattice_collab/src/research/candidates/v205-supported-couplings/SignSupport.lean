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

theorem entry_transport (f : VecR → ℝ) (x y : VecR) (a b s : ℝ)
    (h : ∀ v, a * f (star y v) = s * b * f (star x v)) (i j : Fin 8) :
    a * cmEntry f y i j = s * b * cmEntry f x i j := by
  unfold cmEntry
  linear_combination (h (coord i + coord j) - h (coord i) - h (coord j)) / 2

def supportCut (A B : Finset (Fin 8)) (x : VecR) : Prop :=
  (∀ i ∈ A, x i = 0) ∨ (∀ j ∈ B, x j = 0)

theorem supportCut_of_products (A B : Finset (Fin 8)) (x : VecR)
    (h : ∀ i ∈ A, ∀ j ∈ B, x i * x j = 0) : supportCut A B x := by
  classical
  by_cases ha : ∀ i ∈ A, x i = 0
  · exact Or.inl ha
  · push_neg at ha
    obtain ⟨i, hi, hxi⟩ := ha
    exact Or.inr (fun j hj => (mul_eq_zero.mp (h i hi j hj)).resolve_left hxi)

theorem star_coord_0 (x : VecR) : star x (coord 0) =
    ![(1) * x 0, (1) * x 1, (1) * x 2, (1) * x 3, (1) * x 4, (1) * x 5, (1) * x 6, (1) * x 7] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem star_coord_1 (x : VecR) : star x (coord 1) =
    ![(-2) * x 1, (1) * x 0, (-2) * x 3, (1) * x 2, (-2) * x 5, (1) * x 4, (2) * x 7, (-1) * x 6] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem star_coord_2 (x : VecR) : star x (coord 2) =
    ![(-3) * x 2, (3) * x 3, (1) * x 0, (-1) * x 1, (3) * x 6, (3) * x 7, (-1) * x 4, (-1) * x 5] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem star_coord_3 (x : VecR) : star x (coord 3) =
    ![(-6) * x 3, (-3) * x 2, (2) * x 1, (1) * x 0, (6) * x 7, (-3) * x 6, (2) * x 5, (-1) * x 4] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem star_coord_4 (x : VecR) : star x (coord 4) =
    ![(-1) * x 4, (1) * x 5, (-1) * x 6, (-1) * x 7, (1) * x 0, (-1) * x 1, (1) * x 2, (1) * x 3] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem star_coord_5 (x : VecR) : star x (coord 5) =
    ![(-2) * x 5, (-1) * x 4, (-2) * x 7, (1) * x 6, (2) * x 1, (1) * x 0, (-2) * x 3, (1) * x 2] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem star_coord_6 (x : VecR) : star x (coord 6) =
    ![(-3) * x 6, (-3) * x 7, (1) * x 4, (-1) * x 5, (-3) * x 2, (3) * x 3, (1) * x 0, (1) * x 1] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem star_coord_7 (x : VecR) : star x (coord 7) =
    ![(-6) * x 7, (3) * x 6, (2) * x 5, (1) * x 4, (-6) * x 3, (-3) * x 2, (-2) * x 1, (1) * x 0] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Matrix.cons_val, Fin.reduceFinMk, Fin.ext_iff]

theorem entry_cm2_0_0 (x : VecR) : cmEntry cm2 x 0 0 =
    (2) * x 0 * x 1 + (6) * x 2 * x 3 + (2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_0_2 (x : VecR) : cmEntry cm2 x 0 2 =
    (6) * x 0 * x 3 + (-6) * x 1 * x 2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_2]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_0_3 (x : VecR) : cmEntry cm2 x 0 3 =
    (-6) * x 4 * x 6 + (12) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_3]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_0_4 (x : VecR) : cmEntry cm2 x 0 4 =
    (2) * x 0 * x 5 + (-2) * x 1 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_4]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_0_5 (x : VecR) : cmEntry cm2 x 0 5 =
    (6) * x 2 * x 6 + (-12) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_5]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_0_6 (x : VecR) : cmEntry cm2 x 0 6 =
    (-6) * x 2 * x 5 + (6) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_6]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_0_7 (x : VecR) : cmEntry cm2 x 0 7 =
    (6) * x 0 * x 6 + (-12) * x 1 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_7]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_2_2 (x : VecR) : cmEntry cm2 x 2 2 =
    (-6) * x 0 * x 1 + (-18) * x 2 * x 3 + (6) * x 4 * x 5 + (18) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_2_4 (x : VecR) : cmEntry cm2 x 2 4 =
    (-6) * x 2 * x 5 + (-6) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_4]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_2_5 (x : VecR) : cmEntry cm2 x 2 5 =
    (6) * x 0 * x 6 + (12) * x 1 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_5]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_2_6 (x : VecR) : cmEntry cm2 x 2 6 =
    (-6) * x 0 * x 5 + (-6) * x 1 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_6]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_2_7 (x : VecR) : cmEntry cm2 x 2 7 =
    (-18) * x 2 * x 6 + (-36) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_7]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_4_4 (x : VecR) : cmEntry cm2 x 4 4 =
    (-2) * x 0 * x 1 + (6) * x 2 * x 3 + (-2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_4_6 (x : VecR) : cmEntry cm2 x 4 6 =
    (6) * x 0 * x 3 + (6) * x 1 * x 2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_6]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_4_7 (x : VecR) : cmEntry cm2 x 4 7 =
    (-6) * x 4 * x 6 + (-12) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_7]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_6_6 (x : VecR) : cmEntry cm2 x 6 6 =
    (6) * x 0 * x 1 + (-18) * x 2 * x 3 + (-6) * x 4 * x 5 + (18) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_6]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_0 (x : VecR) : cmEntry cm3 x 0 0 =
    (2) * x 0 * x 2 + (4) * x 1 * x 3 + (2) * x 4 * x 6 + (4) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_1 (x : VecR) : cmEntry cm3 x 0 1 =
    (4) * x 4 * x 7 + (-4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_1]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_3 (x : VecR) : cmEntry cm3 x 0 3 =
    (4) * x 0 * x 1 + (-12) * x 2 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_3]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_4 (x : VecR) : cmEntry cm3 x 0 4 =
    (-4) * x 1 * x 7 + (4) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_4]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_5 (x : VecR) : cmEntry cm3 x 0 5 =
    (4) * x 1 * x 6 + (-4) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_5]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_6 (x : VecR) : cmEntry cm3 x 0 6 =
    (2) * x 0 * x 4 + (-6) * x 2 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_6]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_7 (x : VecR) : cmEntry cm3 x 0 7 =
    (4) * x 0 * x 5 + (-12) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_7]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_1_1 (x : VecR) : cmEntry cm3 x 1 1 =
    (4) * x 0 * x 2 + (8) * x 1 * x 3 + (-4) * x 4 * x 6 + (-8) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_1_4 (x : VecR) : cmEntry cm3 x 1 4 =
    (4) * x 1 * x 6 + (4) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_4]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_1_5 (x : VecR) : cmEntry cm3 x 1 5 =
    (8) * x 1 * x 7 + (8) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_5]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_1_6 (x : VecR) : cmEntry cm3 x 1 6 =
    (-4) * x 0 * x 5 + (-12) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_6]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_1_7 (x : VecR) : cmEntry cm3 x 1 7 =
    (4) * x 0 * x 4 + (12) * x 2 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_7]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_4_4 (x : VecR) : cmEntry cm3 x 4 4 =
    (2) * x 0 * x 2 + (-4) * x 1 * x 3 + (2) * x 4 * x 6 + (-4) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_4_5 (x : VecR) : cmEntry cm3 x 4 5 =
    (4) * x 4 * x 7 + (4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_5]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_4_7 (x : VecR) : cmEntry cm3 x 4 7 =
    (-4) * x 0 * x 1 + (-12) * x 2 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_7]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_5_5 (x : VecR) : cmEntry cm3 x 5 5 =
    (4) * x 0 * x 2 + (-8) * x 1 * x 3 + (-4) * x 4 * x 6 + (8) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_5]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_0 (x : VecR) : cmEntry cm6 x 0 0 =
    (2) * x 0 * x 3 + (2) * x 1 * x 2 + (2) * x 4 * x 7 + (2) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_1 (x : VecR) : cmEntry cm6 x 0 1 =
    (2) * x 0 * x 2 + (-4) * x 1 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_1]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_2 (x : VecR) : cmEntry cm6 x 0 2 =
    (-2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_2]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_4 (x : VecR) : cmEntry cm6 x 0 4 =
    (-2) * x 1 * x 6 + (2) * x 2 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_4]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_5 (x : VecR) : cmEntry cm6 x 0 5 =
    (2) * x 0 * x 6 + (-4) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_5]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_6 (x : VecR) : cmEntry cm6 x 0 6 =
    (2) * x 1 * x 4 + (-6) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_6]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_7 (x : VecR) : cmEntry cm6 x 0 7 =
    (2) * x 0 * x 4 + (-12) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_7]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_1_1 (x : VecR) : cmEntry cm6 x 1 1 =
    (-4) * x 0 * x 3 + (-4) * x 1 * x 2 + (4) * x 4 * x 7 + (4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_1_4 (x : VecR) : cmEntry cm6 x 1 4 =
    (-2) * x 0 * x 6 + (-4) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_4]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_1_5 (x : VecR) : cmEntry cm6 x 1 5 =
    (-4) * x 1 * x 6 + (-4) * x 2 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_5]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_1_6 (x : VecR) : cmEntry cm6 x 1 6 =
    (2) * x 0 * x 4 + (12) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_6]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_1_7 (x : VecR) : cmEntry cm6 x 1 7 =
    (-4) * x 1 * x 4 + (-12) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_7]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_4_4 (x : VecR) : cmEntry cm6 x 4 4 =
    (2) * x 0 * x 3 + (-2) * x 1 * x 2 + (2) * x 4 * x 7 + (-2) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_4_5 (x : VecR) : cmEntry cm6 x 4 5 =
    (2) * x 0 * x 2 + (4) * x 1 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_5]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_4_6 (x : VecR) : cmEntry cm6 x 4 6 =
    (2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_6]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_5_5 (x : VecR) : cmEntry cm6 x 5 5 =
    (-4) * x 0 * x 3 + (4) * x 1 * x 2 + (4) * x 4 * x 7 + (-4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_5]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem product_mpm_0_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 1 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 0
  have z1 := entry_transport cm2 x y a b (-1) h2 2 2
  have z2 := entry_transport cm2 x y a b (-1) h2 4 4
  have z3 := entry_transport cm2 x y a b (-1) h2 6 6
  have z4 := entry_transport cm3 x y a b (1) h3 0 3
  have z5 := entry_transport cm3 x y a b (1) h3 4 7
  have hp : b * (x 0 * x 1) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm3_0_3, entry_cm3_4_7] at z0 z1 z2 z3 z4 z5
    linear_combination (1/16) * z0 + (-1/48) * z1 + (-1/16) * z2 + (1/48) * z3 + (-1/16) * z4 + (1/16) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_0_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (_h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 2 = 0 := by
  have z0 := entry_transport cm3 x y a b (1) h3 0 0
  have z1 := entry_transport cm3 x y a b (1) h3 1 1
  have z2 := entry_transport cm3 x y a b (1) h3 4 4
  have z3 := entry_transport cm3 x y a b (1) h3 5 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 1
  have z5 := entry_transport cm6 x y a b (-1) h4 4 5
  have hp : b * (x 0 * x 2) = 0 := by
    simp only [entry_cm3_0_0, entry_cm3_1_1, entry_cm3_4_4, entry_cm3_5_5, entry_cm6_0_1, entry_cm6_4_5] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/16) * z0 + (-1/32) * z1 + (-1/16) * z2 + (-1/32) * z3 + (1/8) * z4 + (1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_0_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 4 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 5
  have z1 := entry_transport cm2 x y a b (-1) h2 2 7
  have z2 := entry_transport cm3 x y a b (1) h3 0 6
  have z3 := entry_transport cm3 x y a b (1) h3 1 7
  have z4 := entry_transport cm6 x y a b (-1) h4 0 7
  have hp : b * (x 0 * x 4) = 0 := by
    simp only [entry_cm2_0_5, entry_cm2_2_7, entry_cm3_0_6, entry_cm3_1_7, entry_cm6_0_7] at z0 z1 z2 z3 z4
    linear_combination (-1/8) * z0 + (-1/24) * z1 + (-1/8) * z2 + (-1/16) * z3 + (1/4) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_0_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 4
  have z1 := entry_transport cm2 x y a b (-1) h2 2 6
  have z2 := entry_transport cm3 x y a b (1) h3 0 7
  have z3 := entry_transport cm3 x y a b (1) h3 1 6
  have hp : b * (x 0 * x 5) = 0 := by
    simp only [entry_cm2_0_4, entry_cm2_2_6, entry_cm3_0_7, entry_cm3_1_6] at z0 z1 z2 z3
    linear_combination (1/8) * z0 + (-1/24) * z1 + (-1/16) * z2 + (1/16) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_3_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (_h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 3 * x 1 = 0 := by
  have z0 := entry_transport cm3 x y a b (1) h3 0 0
  have z1 := entry_transport cm3 x y a b (1) h3 1 1
  have z2 := entry_transport cm3 x y a b (1) h3 4 4
  have z3 := entry_transport cm3 x y a b (1) h3 5 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 1
  have z5 := entry_transport cm6 x y a b (-1) h4 4 5
  have hp : b * (x 3 * x 1) = 0 := by
    simp only [entry_cm3_0_0, entry_cm3_1_1, entry_cm3_4_4, entry_cm3_5_5, entry_cm6_0_1, entry_cm6_4_5] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/32) * z0 + (-1/64) * z1 + (1/32) * z2 + (1/64) * z3 + (-1/16) * z4 + (1/16) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_3_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 3 * x 2 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 0
  have z1 := entry_transport cm2 x y a b (-1) h2 2 2
  have z2 := entry_transport cm2 x y a b (-1) h2 4 4
  have z3 := entry_transport cm2 x y a b (-1) h2 6 6
  have z4 := entry_transport cm3 x y a b (1) h3 0 3
  have z5 := entry_transport cm3 x y a b (1) h3 4 7
  have hp : b * (x 3 * x 2) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm3_0_3, entry_cm3_4_7] at z0 z1 z2 z3 z4 z5
    linear_combination (1/48) * z0 + (-1/144) * z1 + (1/48) * z2 + (-1/144) * z3 + (1/48) * z4 + (1/48) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_3_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 3 * x 4 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 6
  have z1 := entry_transport cm2 x y a b (-1) h2 2 4
  have z2 := entry_transport cm3 x y a b (1) h3 0 5
  have z3 := entry_transport cm3 x y a b (1) h3 1 4
  have hp : b * (x 3 * x 4) = 0 := by
    simp only [entry_cm2_0_6, entry_cm2_2_4, entry_cm3_0_5, entry_cm3_1_4] at z0 z1 z2 z3
    linear_combination (1/24) * z0 + (-1/24) * z1 + (1/16) * z2 + (-1/16) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_3_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 3 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 7
  have z1 := entry_transport cm2 x y a b (-1) h2 2 5
  have z2 := entry_transport cm3 x y a b (1) h3 0 4
  have z3 := entry_transport cm3 x y a b (1) h3 1 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 5
  have hp : b * (x 3 * x 5) = 0 := by
    simp only [entry_cm2_0_7, entry_cm2_2_5, entry_cm3_0_4, entry_cm3_1_5, entry_cm6_0_5] at z0 z1 z2 z3 z4
    linear_combination (1/48) * z0 + (1/48) * z1 + (-1/16) * z2 + (-1/32) * z3 + (-1/8) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_6_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 6 * x 1 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 6
  have z1 := entry_transport cm2 x y a b (-1) h2 2 4
  have z2 := entry_transport cm3 x y a b (1) h3 0 5
  have z3 := entry_transport cm3 x y a b (1) h3 1 4
  have z4 := entry_transport cm6 x y a b (-1) h4 0 4
  have hp : b * (x 6 * x 1) = 0 := by
    simp only [entry_cm2_0_6, entry_cm2_2_4, entry_cm3_0_5, entry_cm3_1_4, entry_cm6_0_4] at z0 z1 z2 z3 z4
    linear_combination (-1/24) * z0 + (-1/24) * z1 + (-1/16) * z2 + (-1/16) * z3 + (-1/4) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_6_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 6 * x 2 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 5
  have z1 := entry_transport cm2 x y a b (-1) h2 2 7
  have z2 := entry_transport cm3 x y a b (1) h3 0 6
  have z3 := entry_transport cm3 x y a b (1) h3 1 7
  have hp : b * (x 6 * x 2) = 0 := by
    simp only [entry_cm2_0_5, entry_cm2_2_7, entry_cm3_0_6, entry_cm3_1_7] at z0 z1 z2 z3
    linear_combination (1/24) * z0 + (-1/72) * z1 + (1/24) * z2 + (-1/48) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_6_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 6 * x 4 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 3
  have z1 := entry_transport cm2 x y a b (-1) h2 4 7
  have z2 := entry_transport cm3 x y a b (1) h3 0 0
  have z3 := entry_transport cm3 x y a b (1) h3 1 1
  have z4 := entry_transport cm3 x y a b (1) h3 4 4
  have z5 := entry_transport cm3 x y a b (1) h3 5 5
  have hp : b * (x 6 * x 4) = 0 := by
    simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_1_1, entry_cm3_4_4, entry_cm3_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/24) * z0 + (-1/24) * z1 + (-1/16) * z2 + (1/32) * z3 + (-1/16) * z4 + (1/32) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_6_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 6 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 2
  have z1 := entry_transport cm2 x y a b (-1) h2 4 6
  have z2 := entry_transport cm3 x y a b (1) h3 0 1
  have z3 := entry_transport cm3 x y a b (1) h3 4 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 0
  have z5 := entry_transport cm6 x y a b (-1) h4 4 4
  have hp : b * (x 6 * x 5) = 0 := by
    simp only [entry_cm2_0_2, entry_cm2_4_6, entry_cm3_0_1, entry_cm3_4_5, entry_cm6_0_0, entry_cm6_4_4] at z0 z1 z2 z3 z4 z5
    linear_combination (1/24) * z0 + (-1/24) * z1 + (1/16) * z2 + (-1/16) * z3 + (1/8) * z4 + (-1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_7_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 1 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 7
  have z1 := entry_transport cm2 x y a b (-1) h2 2 5
  have z2 := entry_transport cm3 x y a b (1) h3 0 4
  have z3 := entry_transport cm3 x y a b (1) h3 1 5
  have hp : b * (x 7 * x 1) = 0 := by
    simp only [entry_cm2_0_7, entry_cm2_2_5, entry_cm3_0_4, entry_cm3_1_5] at z0 z1 z2 z3
    linear_combination (-1/48) * z0 + (1/48) * z1 + (1/16) * z2 + (-1/32) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_7_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 2 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 4
  have z1 := entry_transport cm2 x y a b (-1) h2 2 6
  have z2 := entry_transport cm3 x y a b (1) h3 0 7
  have z3 := entry_transport cm3 x y a b (1) h3 1 6
  have z4 := entry_transport cm6 x y a b (-1) h4 0 6
  have hp : b * (x 7 * x 2) = 0 := by
    simp only [entry_cm2_0_4, entry_cm2_2_6, entry_cm3_0_7, entry_cm3_1_6, entry_cm6_0_6] at z0 z1 z2 z3 z4
    linear_combination (-1/24) * z0 + (-1/72) * z1 + (1/48) * z2 + (1/48) * z3 + (-1/12) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_7_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 4 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 2
  have z1 := entry_transport cm2 x y a b (-1) h2 4 6
  have z2 := entry_transport cm3 x y a b (1) h3 0 1
  have z3 := entry_transport cm3 x y a b (1) h3 4 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 0
  have z5 := entry_transport cm6 x y a b (-1) h4 4 4
  have hp : b * (x 7 * x 4) = 0 := by
    simp only [entry_cm2_0_2, entry_cm2_4_6, entry_cm3_0_1, entry_cm3_4_5, entry_cm6_0_0, entry_cm6_4_4] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/24) * z0 + (-1/24) * z1 + (-1/16) * z2 + (-1/16) * z3 + (1/8) * z4 + (1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mpm_7_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 3
  have z1 := entry_transport cm2 x y a b (-1) h2 4 7
  have z2 := entry_transport cm3 x y a b (1) h3 0 0
  have z3 := entry_transport cm3 x y a b (1) h3 1 1
  have z4 := entry_transport cm3 x y a b (1) h3 4 4
  have z5 := entry_transport cm3 x y a b (1) h3 5 5
  have hp : b * (x 7 * x 5) = 0 := by
    simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_1_1, entry_cm3_4_4, entry_cm3_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (1/48) * z0 + (-1/48) * z1 + (-1/32) * z2 + (1/64) * z3 + (1/32) * z4 + (-1/64) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_0_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 1 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 0
  have z1 := entry_transport cm2 x y a b (1) h2 2 2
  have z2 := entry_transport cm2 x y a b (1) h2 4 4
  have z3 := entry_transport cm2 x y a b (1) h2 6 6
  have z4 := entry_transport cm3 x y a b (-1) h3 0 3
  have z5 := entry_transport cm3 x y a b (-1) h3 4 7
  have hp : b * (x 0 * x 1) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm3_0_3, entry_cm3_4_7] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/16) * z0 + (1/48) * z1 + (1/16) * z2 + (-1/48) * z3 + (1/16) * z4 + (-1/16) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_0_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 2
  have z1 := entry_transport cm2 x y a b (1) h2 4 6
  have z2 := entry_transport cm3 x y a b (-1) h3 0 1
  have z3 := entry_transport cm3 x y a b (-1) h3 4 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 0
  have z5 := entry_transport cm6 x y a b (-1) h4 4 4
  have hp : b * (x 0 * x 3) = 0 := by
    simp only [entry_cm2_0_2, entry_cm2_4_6, entry_cm3_0_1, entry_cm3_4_5, entry_cm6_0_0, entry_cm6_4_4] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/24) * z0 + (-1/24) * z1 + (-1/16) * z2 + (-1/16) * z3 + (1/8) * z4 + (1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_0_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 4
  have z1 := entry_transport cm2 x y a b (1) h2 2 6
  have z2 := entry_transport cm3 x y a b (-1) h3 0 7
  have z3 := entry_transport cm3 x y a b (-1) h3 1 6
  have hp : b * (x 0 * x 5) = 0 := by
    simp only [entry_cm2_0_4, entry_cm2_2_6, entry_cm3_0_7, entry_cm3_1_6] at z0 z1 z2 z3
    linear_combination (-1/8) * z0 + (1/24) * z1 + (1/16) * z2 + (-1/16) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_0_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 6 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 7
  have z1 := entry_transport cm2 x y a b (1) h2 2 5
  have z2 := entry_transport cm3 x y a b (-1) h3 0 4
  have z3 := entry_transport cm3 x y a b (-1) h3 1 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 5
  have hp : b * (x 0 * x 6) = 0 := by
    simp only [entry_cm2_0_7, entry_cm2_2_5, entry_cm3_0_4, entry_cm3_1_5, entry_cm6_0_5] at z0 z1 z2 z3 z4
    linear_combination (-1/24) * z0 + (-1/24) * z1 + (1/8) * z2 + (1/16) * z3 + (1/4) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_2_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 2 * x 1 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 2
  have z1 := entry_transport cm2 x y a b (1) h2 4 6
  have z2 := entry_transport cm3 x y a b (-1) h3 0 1
  have z3 := entry_transport cm3 x y a b (-1) h3 4 5
  have z4 := entry_transport cm6 x y a b (-1) h4 0 0
  have z5 := entry_transport cm6 x y a b (-1) h4 4 4
  have hp : b * (x 2 * x 1) = 0 := by
    simp only [entry_cm2_0_2, entry_cm2_4_6, entry_cm3_0_1, entry_cm3_4_5, entry_cm6_0_0, entry_cm6_4_4] at z0 z1 z2 z3 z4 z5
    linear_combination (1/24) * z0 + (-1/24) * z1 + (1/16) * z2 + (-1/16) * z3 + (1/8) * z4 + (-1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_2_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 2 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 0
  have z1 := entry_transport cm2 x y a b (1) h2 2 2
  have z2 := entry_transport cm2 x y a b (1) h2 4 4
  have z3 := entry_transport cm2 x y a b (1) h2 6 6
  have z4 := entry_transport cm3 x y a b (-1) h3 0 3
  have z5 := entry_transport cm3 x y a b (-1) h3 4 7
  have hp : b * (x 2 * x 3) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm3_0_3, entry_cm3_4_7] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/48) * z0 + (1/144) * z1 + (-1/48) * z2 + (1/144) * z3 + (-1/48) * z4 + (-1/48) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_2_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 2 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 6
  have z1 := entry_transport cm2 x y a b (1) h2 2 4
  have z2 := entry_transport cm3 x y a b (-1) h3 0 5
  have z3 := entry_transport cm3 x y a b (-1) h3 1 4
  have z4 := entry_transport cm6 x y a b (-1) h4 0 4
  have hp : b * (x 2 * x 5) = 0 := by
    simp only [entry_cm2_0_6, entry_cm2_2_4, entry_cm3_0_5, entry_cm3_1_4, entry_cm6_0_4] at z0 z1 z2 z3 z4
    linear_combination (1/24) * z0 + (1/24) * z1 + (1/16) * z2 + (1/16) * z3 + (1/4) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_2_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 2 * x 6 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 5
  have z1 := entry_transport cm2 x y a b (1) h2 2 7
  have z2 := entry_transport cm3 x y a b (-1) h3 0 6
  have z3 := entry_transport cm3 x y a b (-1) h3 1 7
  have hp : b * (x 2 * x 6) = 0 := by
    simp only [entry_cm2_0_5, entry_cm2_2_7, entry_cm3_0_6, entry_cm3_1_7] at z0 z1 z2 z3
    linear_combination (-1/24) * z0 + (1/72) * z1 + (-1/24) * z2 + (1/48) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_4_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 4 * x 1 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 4
  have z1 := entry_transport cm2 x y a b (1) h2 2 6
  have z2 := entry_transport cm3 x y a b (-1) h3 0 7
  have z3 := entry_transport cm3 x y a b (-1) h3 1 6
  have z4 := entry_transport cm6 x y a b (-1) h4 0 6
  have hp : b * (x 4 * x 1) = 0 := by
    simp only [entry_cm2_0_4, entry_cm2_2_6, entry_cm3_0_7, entry_cm3_1_6, entry_cm6_0_6] at z0 z1 z2 z3 z4
    linear_combination (1/8) * z0 + (1/24) * z1 + (-1/16) * z2 + (-1/16) * z3 + (1/4) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_4_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 4 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 6
  have z1 := entry_transport cm2 x y a b (1) h2 2 4
  have z2 := entry_transport cm3 x y a b (-1) h3 0 5
  have z3 := entry_transport cm3 x y a b (-1) h3 1 4
  have hp : b * (x 4 * x 3) = 0 := by
    simp only [entry_cm2_0_6, entry_cm2_2_4, entry_cm3_0_5, entry_cm3_1_4] at z0 z1 z2 z3
    linear_combination (-1/24) * z0 + (1/24) * z1 + (-1/16) * z2 + (1/16) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_4_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 4 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 0
  have z1 := entry_transport cm2 x y a b (1) h2 2 2
  have z2 := entry_transport cm2 x y a b (1) h2 4 4
  have z3 := entry_transport cm2 x y a b (1) h2 6 6
  have z4 := entry_transport cm6 x y a b (-1) h4 0 2
  have z5 := entry_transport cm6 x y a b (-1) h4 4 6
  have hp : b * (x 4 * x 5) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm6_0_2, entry_cm6_4_6] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/16) * z0 + (-1/48) * z1 + (1/16) * z2 + (1/48) * z3 + (-1/8) * z4 + (1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_4_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 4 * x 6 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 3
  have z1 := entry_transport cm2 x y a b (1) h2 4 7
  have z2 := entry_transport cm3 x y a b (-1) h3 0 0
  have z3 := entry_transport cm3 x y a b (-1) h3 1 1
  have z4 := entry_transport cm3 x y a b (-1) h3 4 4
  have z5 := entry_transport cm3 x y a b (-1) h3 5 5
  have hp : b * (x 4 * x 6) = 0 := by
    simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_1_1, entry_cm3_4_4, entry_cm3_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (1/24) * z0 + (1/24) * z1 + (1/16) * z2 + (-1/32) * z3 + (1/16) * z4 + (-1/32) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_7_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 1 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 7
  have z1 := entry_transport cm2 x y a b (1) h2 2 5
  have z2 := entry_transport cm3 x y a b (-1) h3 0 4
  have z3 := entry_transport cm3 x y a b (-1) h3 1 5
  have hp : b * (x 7 * x 1) = 0 := by
    simp only [entry_cm2_0_7, entry_cm2_2_5, entry_cm3_0_4, entry_cm3_1_5] at z0 z1 z2 z3
    linear_combination (1/48) * z0 + (-1/48) * z1 + (-1/16) * z2 + (1/32) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_7_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 5
  have z1 := entry_transport cm2 x y a b (1) h2 2 7
  have z2 := entry_transport cm3 x y a b (-1) h3 0 6
  have z3 := entry_transport cm3 x y a b (-1) h3 1 7
  have z4 := entry_transport cm6 x y a b (-1) h4 0 7
  have hp : b * (x 7 * x 3) = 0 := by
    simp only [entry_cm2_0_5, entry_cm2_2_7, entry_cm3_0_6, entry_cm3_1_7, entry_cm6_0_7] at z0 z1 z2 z3 z4
    linear_combination (1/48) * z0 + (1/144) * z1 + (1/48) * z2 + (1/96) * z3 + (-1/24) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_7_5 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (_h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 5 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 3
  have z1 := entry_transport cm2 x y a b (1) h2 4 7
  have z2 := entry_transport cm3 x y a b (-1) h3 0 0
  have z3 := entry_transport cm3 x y a b (-1) h3 1 1
  have z4 := entry_transport cm3 x y a b (-1) h3 4 4
  have z5 := entry_transport cm3 x y a b (-1) h3 5 5
  have hp : b * (x 7 * x 5) = 0 := by
    simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_1_1, entry_cm3_4_4, entry_cm3_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/48) * z0 + (1/48) * z1 + (1/32) * z2 + (-1/64) * z3 + (-1/32) * z4 + (1/64) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_pmm_7_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 7 * x 6 = 0 := by
  have z0 := entry_transport cm2 x y a b (1) h2 0 0
  have z1 := entry_transport cm2 x y a b (1) h2 2 2
  have z2 := entry_transport cm2 x y a b (1) h2 4 4
  have z3 := entry_transport cm2 x y a b (1) h2 6 6
  have z4 := entry_transport cm6 x y a b (-1) h4 0 2
  have z5 := entry_transport cm6 x y a b (-1) h4 4 6
  have hp : b * (x 7 * x 6) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm6_0_2, entry_cm6_4_6] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/48) * z0 + (-1/144) * z1 + (-1/48) * z2 + (-1/144) * z3 + (1/24) * z4 + (1/24) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_0_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 0 * x 2 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 3
  have z1 := entry_transport cm2 x y a b (-1) h2 4 7
  have z2 := entry_transport cm3 x y a b (-1) h3 0 0
  have z3 := entry_transport cm3 x y a b (-1) h3 4 4
  have z4 := entry_transport cm6 x y a b (1) h4 0 1
  have z5 := entry_transport cm6 x y a b (1) h4 4 5
  have hp : b * (x 0 * x 2) = 0 := by
    simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_4_4, entry_cm6_0_1, entry_cm6_4_5] at z0 z1 z2 z3 z4 z5
    linear_combination (1/24) * z0 + (1/24) * z1 + (1/8) * z2 + (1/8) * z3 + (-1/8) * z4 + (-1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_0_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 0 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 2
  have z1 := entry_transport cm2 x y a b (-1) h2 4 6
  have z2 := entry_transport cm6 x y a b (1) h4 0 0
  have z3 := entry_transport cm6 x y a b (1) h4 1 1
  have z4 := entry_transport cm6 x y a b (1) h4 4 4
  have z5 := entry_transport cm6 x y a b (1) h4 5 5
  have hp : b * (x 0 * x 3) = 0 := by
    simp only [entry_cm2_0_2, entry_cm2_4_6, entry_cm6_0_0, entry_cm6_1_1, entry_cm6_4_4, entry_cm6_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (1/24) * z0 + (1/24) * z1 + (-1/16) * z2 + (1/32) * z3 + (-1/16) * z4 + (1/32) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_0_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 0 * x 4 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 5
  have z1 := entry_transport cm2 x y a b (-1) h2 2 7
  have z2 := entry_transport cm3 x y a b (-1) h3 0 6
  have z3 := entry_transport cm6 x y a b (1) h4 0 7
  have z4 := entry_transport cm6 x y a b (1) h4 1 6
  have hp : b * (x 0 * x 4) = 0 := by
    simp only [entry_cm2_0_5, entry_cm2_2_7, entry_cm3_0_6, entry_cm6_0_7, entry_cm6_1_6] at z0 z1 z2 z3 z4
    linear_combination (1/8) * z0 + (-1/24) * z1 + (1/4) * z2 + (-1/8) * z3 + (-1/8) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_0_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 0 * x 6 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 7
  have z1 := entry_transport cm2 x y a b (-1) h2 2 5
  have z2 := entry_transport cm6 x y a b (1) h4 0 5
  have z3 := entry_transport cm6 x y a b (1) h4 1 4
  have hp : b * (x 0 * x 6) = 0 := by
    simp only [entry_cm2_0_7, entry_cm2_2_5, entry_cm6_0_5, entry_cm6_1_4] at z0 z1 z2 z3
    linear_combination (1/24) * z0 + (1/24) * z1 + (-1/8) * z2 + (1/8) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_1_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 1 * x 2 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 2
  have z1 := entry_transport cm2 x y a b (-1) h2 4 6
  have z2 := entry_transport cm6 x y a b (1) h4 0 0
  have z3 := entry_transport cm6 x y a b (1) h4 1 1
  have z4 := entry_transport cm6 x y a b (1) h4 4 4
  have z5 := entry_transport cm6 x y a b (1) h4 5 5
  have hp : b * (x 1 * x 2) = 0 := by
    simp only [entry_cm2_0_2, entry_cm2_4_6, entry_cm6_0_0, entry_cm6_1_1, entry_cm6_4_4, entry_cm6_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/24) * z0 + (1/24) * z1 + (-1/16) * z2 + (1/32) * z3 + (1/16) * z4 + (-1/32) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_1_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 1 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 3
  have z1 := entry_transport cm2 x y a b (-1) h2 4 7
  have z2 := entry_transport cm3 x y a b (-1) h3 0 0
  have z3 := entry_transport cm3 x y a b (-1) h3 4 4
  have z4 := entry_transport cm6 x y a b (1) h4 0 1
  have z5 := entry_transport cm6 x y a b (1) h4 4 5
  have hp : b * (x 1 * x 3) = 0 := by
    simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_4_4, entry_cm6_0_1, entry_cm6_4_5] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/48) * z0 + (1/48) * z1 + (1/16) * z2 + (-1/16) * z3 + (1/16) * z4 + (-1/16) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_1_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 1 * x 4 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 4
  have z1 := entry_transport cm2 x y a b (-1) h2 2 6
  have z2 := entry_transport cm6 x y a b (1) h4 0 6
  have z3 := entry_transport cm6 x y a b (1) h4 1 7
  have hp : b * (x 1 * x 4) = 0 := by
    simp only [entry_cm2_0_4, entry_cm2_2_6, entry_cm6_0_6, entry_cm6_1_7] at z0 z1 z2 z3
    linear_combination (-1/8) * z0 + (-1/24) * z1 + (-1/8) * z2 + (1/16) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_1_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 1 * x 6 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 6
  have z1 := entry_transport cm2 x y a b (-1) h2 2 4
  have z2 := entry_transport cm3 x y a b (-1) h3 0 5
  have z3 := entry_transport cm6 x y a b (1) h4 0 4
  have z4 := entry_transport cm6 x y a b (1) h4 1 5
  have hp : b * (x 1 * x 6) = 0 := by
    simp only [entry_cm2_0_6, entry_cm2_2_4, entry_cm3_0_5, entry_cm6_0_4, entry_cm6_1_5] at z0 z1 z2 z3 z4
    linear_combination (1/24) * z0 + (-1/24) * z1 + (1/8) * z2 + (1/8) * z3 + (1/16) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_5_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 5 * x 2 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 6
  have z1 := entry_transport cm2 x y a b (-1) h2 2 4
  have z2 := entry_transport cm6 x y a b (1) h4 0 4
  have z3 := entry_transport cm6 x y a b (1) h4 1 5
  have hp : b * (x 5 * x 2) = 0 := by
    simp only [entry_cm2_0_6, entry_cm2_2_4, entry_cm6_0_4, entry_cm6_1_5] at z0 z1 z2 z3
    linear_combination (-1/24) * z0 + (-1/24) * z1 + (-1/8) * z2 + (1/16) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_5_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 5 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 7
  have z1 := entry_transport cm2 x y a b (-1) h2 2 5
  have z2 := entry_transport cm3 x y a b (-1) h3 0 4
  have z3 := entry_transport cm6 x y a b (1) h4 0 5
  have z4 := entry_transport cm6 x y a b (1) h4 1 4
  have hp : b * (x 5 * x 3) = 0 := by
    simp only [entry_cm2_0_7, entry_cm2_2_5, entry_cm3_0_4, entry_cm6_0_5, entry_cm6_1_4] at z0 z1 z2 z3 z4
    linear_combination (-1/48) * z0 + (1/48) * z1 + (1/8) * z2 + (1/16) * z3 + (1/16) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_5_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 5 * x 4 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 0
  have z1 := entry_transport cm2 x y a b (-1) h2 2 2
  have z2 := entry_transport cm2 x y a b (-1) h2 4 4
  have z3 := entry_transport cm2 x y a b (-1) h2 6 6
  have z4 := entry_transport cm6 x y a b (1) h4 0 2
  have z5 := entry_transport cm6 x y a b (1) h4 4 6
  have hp : b * (x 5 * x 4) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm6_0_2, entry_cm6_4_6] at z0 z1 z2 z3 z4 z5
    linear_combination (1/16) * z0 + (1/48) * z1 + (-1/16) * z2 + (-1/48) * z3 + (1/8) * z4 + (-1/8) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_5_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (_h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 5 * x 6 = 0 := by
  have z0 := entry_transport cm3 x y a b (-1) h3 0 1
  have z1 := entry_transport cm3 x y a b (-1) h3 4 5
  have z2 := entry_transport cm6 x y a b (1) h4 0 0
  have z3 := entry_transport cm6 x y a b (1) h4 1 1
  have z4 := entry_transport cm6 x y a b (1) h4 4 4
  have z5 := entry_transport cm6 x y a b (1) h4 5 5
  have hp : b * (x 5 * x 6) = 0 := by
    simp only [entry_cm3_0_1, entry_cm3_4_5, entry_cm6_0_0, entry_cm6_1_1, entry_cm6_4_4, entry_cm6_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (-1/16) * z0 + (1/16) * z1 + (-1/16) * z2 + (-1/32) * z3 + (1/16) * z4 + (1/32) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_7_2 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 7 * x 2 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 4
  have z1 := entry_transport cm2 x y a b (-1) h2 2 6
  have z2 := entry_transport cm3 x y a b (-1) h3 0 7
  have z3 := entry_transport cm6 x y a b (1) h4 0 6
  have z4 := entry_transport cm6 x y a b (1) h4 1 7
  have hp : b * (x 7 * x 2) = 0 := by
    simp only [entry_cm2_0_4, entry_cm2_2_6, entry_cm3_0_7, entry_cm6_0_6, entry_cm6_1_7] at z0 z1 z2 z3 z4
    linear_combination (1/24) * z0 + (-1/72) * z1 + (-1/24) * z2 + (1/24) * z3 + (1/48) * z4
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_7_3 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 7 * x 3 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 5
  have z1 := entry_transport cm2 x y a b (-1) h2 2 7
  have z2 := entry_transport cm6 x y a b (1) h4 0 7
  have z3 := entry_transport cm6 x y a b (1) h4 1 6
  have hp : b * (x 7 * x 3) = 0 := by
    simp only [entry_cm2_0_5, entry_cm2_2_7, entry_cm6_0_7, entry_cm6_1_6] at z0 z1 z2 z3
    linear_combination (-1/48) * z0 + (-1/144) * z1 + (1/48) * z2 + (-1/48) * z3
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_7_4 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (_h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 7 * x 4 = 0 := by
  have z0 := entry_transport cm3 x y a b (-1) h3 0 1
  have z1 := entry_transport cm3 x y a b (-1) h3 4 5
  have z2 := entry_transport cm6 x y a b (1) h4 0 0
  have z3 := entry_transport cm6 x y a b (1) h4 1 1
  have z4 := entry_transport cm6 x y a b (1) h4 4 4
  have z5 := entry_transport cm6 x y a b (1) h4 5 5
  have hp : b * (x 7 * x 4) = 0 := by
    simp only [entry_cm3_0_1, entry_cm3_4_5, entry_cm6_0_0, entry_cm6_1_1, entry_cm6_4_4, entry_cm6_5_5] at z0 z1 z2 z3 z4 z5
    linear_combination (1/16) * z0 + (1/16) * z1 + (-1/16) * z2 + (-1/32) * z3 + (-1/16) * z4 + (-1/32) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem product_mmp_7_6 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (_h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : x 7 * x 6 = 0 := by
  have z0 := entry_transport cm2 x y a b (-1) h2 0 0
  have z1 := entry_transport cm2 x y a b (-1) h2 2 2
  have z2 := entry_transport cm2 x y a b (-1) h2 4 4
  have z3 := entry_transport cm2 x y a b (-1) h2 6 6
  have z4 := entry_transport cm6 x y a b (1) h4 0 2
  have z5 := entry_transport cm6 x y a b (1) h4 4 6
  have hp : b * (x 7 * x 6) = 0 := by
    simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6, entry_cm6_0_2, entry_cm6_4_6] at z0 z1 z2 z3 z4 z5
    linear_combination (1/48) * z0 + (1/144) * z1 + (1/48) * z2 + (1/144) * z3 + (-1/24) * z4 + (-1/24) * z5
  exact (mul_eq_zero.mp hp).resolve_left hb

theorem transport_cut_mpm_left (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : supportCut {0, 3, 6, 7} {1, 2, 4, 5} x := by
  apply supportCut_of_products
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl
  · exact product_mpm_0_1 x y a b hb h2 h3 h4
  · exact product_mpm_0_2 x y a b hb h2 h3 h4
  · exact product_mpm_0_4 x y a b hb h2 h3 h4
  · exact product_mpm_0_5 x y a b hb h2 h3 h4
  · exact product_mpm_3_1 x y a b hb h2 h3 h4
  · exact product_mpm_3_2 x y a b hb h2 h3 h4
  · exact product_mpm_3_4 x y a b hb h2 h3 h4
  · exact product_mpm_3_5 x y a b hb h2 h3 h4
  · exact product_mpm_6_1 x y a b hb h2 h3 h4
  · exact product_mpm_6_2 x y a b hb h2 h3 h4
  · exact product_mpm_6_4 x y a b hb h2 h3 h4
  · exact product_mpm_6_5 x y a b hb h2 h3 h4
  · exact product_mpm_7_1 x y a b hb h2 h3 h4
  · exact product_mpm_7_2 x y a b hb h2 h3 h4
  · exact product_mpm_7_4 x y a b hb h2 h3 h4
  · exact product_mpm_7_5 x y a b hb h2 h3 h4

theorem transport_cut_mpm (x y : VecR) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : supportCut {0, 3, 6, 7} {1, 2, 4, 5} x ∧ supportCut {0, 3, 6, 7} {1, 2, 4, 5} y := by
  refine ⟨transport_cut_mpm_left x y a b hb h2 h3 h4, ?_⟩
  apply transport_cut_mpm_left y x b a ha
  · intro v
    have h := h2 v
    linarith
  · intro v
    have h := h3 v
    linarith
  · intro v
    have h := h4 v
    linarith

theorem transport_cut_pmm_left (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : supportCut {0, 2, 4, 7} {1, 3, 5, 6} x := by
  apply supportCut_of_products
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl
  · exact product_pmm_0_1 x y a b hb h2 h3 h4
  · exact product_pmm_0_3 x y a b hb h2 h3 h4
  · exact product_pmm_0_5 x y a b hb h2 h3 h4
  · exact product_pmm_0_6 x y a b hb h2 h3 h4
  · exact product_pmm_2_1 x y a b hb h2 h3 h4
  · exact product_pmm_2_3 x y a b hb h2 h3 h4
  · exact product_pmm_2_5 x y a b hb h2 h3 h4
  · exact product_pmm_2_6 x y a b hb h2 h3 h4
  · exact product_pmm_4_1 x y a b hb h2 h3 h4
  · exact product_pmm_4_3 x y a b hb h2 h3 h4
  · exact product_pmm_4_5 x y a b hb h2 h3 h4
  · exact product_pmm_4_6 x y a b hb h2 h3 h4
  · exact product_pmm_7_1 x y a b hb h2 h3 h4
  · exact product_pmm_7_3 x y a b hb h2 h3 h4
  · exact product_pmm_7_5 x y a b hb h2 h3 h4
  · exact product_pmm_7_6 x y a b hb h2 h3 h4

theorem transport_cut_pmm (x y : VecR) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : supportCut {0, 2, 4, 7} {1, 3, 5, 6} x ∧ supportCut {0, 2, 4, 7} {1, 3, 5, 6} y := by
  refine ⟨transport_cut_pmm_left x y a b hb h2 h3 h4, ?_⟩
  apply transport_cut_pmm_left y x b a ha
  · intro v
    have h := h2 v
    linarith
  · intro v
    have h := h3 v
    linarith
  · intro v
    have h := h4 v
    linarith

theorem transport_cut_mmp_left (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : supportCut {0, 1, 5, 7} {2, 3, 4, 6} x := by
  apply supportCut_of_products
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl
  · exact product_mmp_0_2 x y a b hb h2 h3 h4
  · exact product_mmp_0_3 x y a b hb h2 h3 h4
  · exact product_mmp_0_4 x y a b hb h2 h3 h4
  · exact product_mmp_0_6 x y a b hb h2 h3 h4
  · exact product_mmp_1_2 x y a b hb h2 h3 h4
  · exact product_mmp_1_3 x y a b hb h2 h3 h4
  · exact product_mmp_1_4 x y a b hb h2 h3 h4
  · exact product_mmp_1_6 x y a b hb h2 h3 h4
  · exact product_mmp_5_2 x y a b hb h2 h3 h4
  · exact product_mmp_5_3 x y a b hb h2 h3 h4
  · exact product_mmp_5_4 x y a b hb h2 h3 h4
  · exact product_mmp_5_6 x y a b hb h2 h3 h4
  · exact product_mmp_7_2 x y a b hb h2 h3 h4
  · exact product_mmp_7_3 x y a b hb h2 h3 h4
  · exact product_mmp_7_4 x y a b hb h2 h3 h4
  · exact product_mmp_7_6 x y a b hb h2 h3 h4

theorem transport_cut_mmp (x y : VecR) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (-1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (1 : ℝ) * b * cm6 (star x v)) : supportCut {0, 1, 5, 7} {2, 3, 4, 6} x ∧ supportCut {0, 1, 5, 7} {2, 3, 4, 6} y := by
  refine ⟨transport_cut_mmp_left x y a b hb h2 h3 h4, ?_⟩
  apply transport_cut_mmp_left y x b a ha
  · intro v
    have h := h2 v
    linarith
  · intro v
    have h := h3 v
    linarith
  · intro v
    have h := h4 v
    linarith

end
end DesertOctavian.V205

