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
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem star_coord_1 (x : VecR) : star x (coord 1) =
    ![(-2) * x 1, (1) * x 0, (-2) * x 3, (1) * x 2, (-2) * x 5, (1) * x 4, (2) * x 7, (-1) * x 6] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem star_coord_2 (x : VecR) : star x (coord 2) =
    ![(-3) * x 2, (3) * x 3, (1) * x 0, (-1) * x 1, (3) * x 6, (3) * x 7, (-1) * x 4, (-1) * x 5] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem star_coord_3 (x : VecR) : star x (coord 3) =
    ![(-6) * x 3, (-3) * x 2, (2) * x 1, (1) * x 0, (6) * x 7, (-3) * x 6, (2) * x 5, (-1) * x 4] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem star_coord_4 (x : VecR) : star x (coord 4) =
    ![(-1) * x 4, (1) * x 5, (-1) * x 6, (-1) * x 7, (1) * x 0, (-1) * x 1, (1) * x 2, (1) * x 3] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem star_coord_5 (x : VecR) : star x (coord 5) =
    ![(-2) * x 5, (-1) * x 4, (-2) * x 7, (1) * x 6, (2) * x 1, (1) * x 0, (-2) * x 3, (1) * x 2] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem star_coord_6 (x : VecR) : star x (coord 6) =
    ![(-3) * x 6, (-3) * x 7, (1) * x 4, (-1) * x 5, (-3) * x 2, (3) * x 3, (1) * x 0, (1) * x 1] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem star_coord_7 (x : VecR) : star x (coord 7) =
    ![(-6) * x 7, (3) * x 6, (2) * x 5, (1) * x 4, (-6) * x 3, (-3) * x 2, (-2) * x 1, (1) * x 0] := by
  funext i
  fin_cases i <;> norm_num [star, coord, Fin.isValue]

theorem entry_cm2_0_0 (x : VecR) : cmEntry cm2 x 0 0 =
    (2) * x 0 * x 1 + (6) * x 2 * x 3 + (2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_0_2 (x : VecR) : cmEntry cm2 x 0 2 =
    (6) * x 0 * x 3 + (-6) * x 1 * x 2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_2]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_0_3 (x : VecR) : cmEntry cm2 x 0 3 =
    (-6) * x 4 * x 6 + (12) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_3]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_0_4 (x : VecR) : cmEntry cm2 x 0 4 =
    (2) * x 0 * x 5 + (-2) * x 1 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_4]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_0_5 (x : VecR) : cmEntry cm2 x 0 5 =
    (6) * x 2 * x 6 + (-12) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_5]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_0_6 (x : VecR) : cmEntry cm2 x 0 6 =
    (-6) * x 2 * x 5 + (6) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_6]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_0_7 (x : VecR) : cmEntry cm2 x 0 7 =
    (6) * x 0 * x 6 + (-12) * x 1 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_7]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_2_2 (x : VecR) : cmEntry cm2 x 2 2 =
    (-6) * x 0 * x 1 + (-18) * x 2 * x 3 + (6) * x 4 * x 5 + (18) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_2_4 (x : VecR) : cmEntry cm2 x 2 4 =
    (-6) * x 2 * x 5 + (-6) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_4]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_2_5 (x : VecR) : cmEntry cm2 x 2 5 =
    (6) * x 0 * x 6 + (12) * x 1 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_5]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_2_6 (x : VecR) : cmEntry cm2 x 2 6 =
    (-6) * x 0 * x 5 + (-6) * x 1 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_6]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_2_7 (x : VecR) : cmEntry cm2 x 2 7 =
    (-18) * x 2 * x 6 + (-36) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_2, star_coord_7]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_4_4 (x : VecR) : cmEntry cm2 x 4 4 =
    (-2) * x 0 * x 1 + (6) * x 2 * x 3 + (-2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_4_6 (x : VecR) : cmEntry cm2 x 4 6 =
    (6) * x 0 * x 3 + (6) * x 1 * x 2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_6]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_4_7 (x : VecR) : cmEntry cm2 x 4 7 =
    (-6) * x 4 * x 6 + (-12) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_7]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm2_6_6 (x : VecR) : cmEntry cm2 x 6 6 =
    (6) * x 0 * x 1 + (-18) * x 2 * x 3 + (-6) * x 4 * x 5 + (18) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_6]
  norm_num [cm2, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_0_0 (x : VecR) : cmEntry cm3 x 0 0 =
    (2) * x 0 * x 2 + (4) * x 1 * x 3 + (2) * x 4 * x 6 + (4) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_0_1 (x : VecR) : cmEntry cm3 x 0 1 =
    (4) * x 4 * x 7 + (-4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_1]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_0_3 (x : VecR) : cmEntry cm3 x 0 3 =
    (4) * x 0 * x 1 + (-12) * x 2 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_3]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_0_4 (x : VecR) : cmEntry cm3 x 0 4 =
    (-4) * x 1 * x 7 + (4) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_4]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_0_5 (x : VecR) : cmEntry cm3 x 0 5 =
    (4) * x 1 * x 6 + (-4) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_5]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_0_6 (x : VecR) : cmEntry cm3 x 0 6 =
    (2) * x 0 * x 4 + (-6) * x 2 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_6]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_0_7 (x : VecR) : cmEntry cm3 x 0 7 =
    (4) * x 0 * x 5 + (-12) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_7]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_1_1 (x : VecR) : cmEntry cm3 x 1 1 =
    (4) * x 0 * x 2 + (8) * x 1 * x 3 + (-4) * x 4 * x 6 + (-8) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_1_4 (x : VecR) : cmEntry cm3 x 1 4 =
    (4) * x 1 * x 6 + (4) * x 3 * x 4 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_4]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_1_5 (x : VecR) : cmEntry cm3 x 1 5 =
    (8) * x 1 * x 7 + (8) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_5]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_1_6 (x : VecR) : cmEntry cm3 x 1 6 =
    (-4) * x 0 * x 5 + (-12) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_6]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_1_7 (x : VecR) : cmEntry cm3 x 1 7 =
    (4) * x 0 * x 4 + (12) * x 2 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_7]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_4_4 (x : VecR) : cmEntry cm3 x 4 4 =
    (2) * x 0 * x 2 + (-4) * x 1 * x 3 + (2) * x 4 * x 6 + (-4) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_4_5 (x : VecR) : cmEntry cm3 x 4 5 =
    (4) * x 4 * x 7 + (4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_5]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_4_7 (x : VecR) : cmEntry cm3 x 4 7 =
    (-4) * x 0 * x 1 + (-12) * x 2 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_7]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm3_5_5 (x : VecR) : cmEntry cm3 x 5 5 =
    (4) * x 0 * x 2 + (-8) * x 1 * x 3 + (-4) * x 4 * x 6 + (8) * x 5 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_5]
  norm_num [cm3, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_0_0 (x : VecR) : cmEntry cm6 x 0 0 =
    (2) * x 0 * x 3 + (2) * x 1 * x 2 + (2) * x 4 * x 7 + (2) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_0_1 (x : VecR) : cmEntry cm6 x 0 1 =
    (2) * x 0 * x 2 + (-4) * x 1 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_1]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_0_2 (x : VecR) : cmEntry cm6 x 0 2 =
    (-2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_2]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_0_4 (x : VecR) : cmEntry cm6 x 0 4 =
    (-2) * x 1 * x 6 + (2) * x 2 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_4]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_0_5 (x : VecR) : cmEntry cm6 x 0 5 =
    (2) * x 0 * x 6 + (-4) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_5]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_0_6 (x : VecR) : cmEntry cm6 x 0 6 =
    (2) * x 1 * x 4 + (-6) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_6]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_0_7 (x : VecR) : cmEntry cm6 x 0 7 =
    (2) * x 0 * x 4 + (-12) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_7]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_1_1 (x : VecR) : cmEntry cm6 x 1 1 =
    (-4) * x 0 * x 3 + (-4) * x 1 * x 2 + (4) * x 4 * x 7 + (4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_1_4 (x : VecR) : cmEntry cm6 x 1 4 =
    (-2) * x 0 * x 6 + (-4) * x 3 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_4]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_1_5 (x : VecR) : cmEntry cm6 x 1 5 =
    (-4) * x 1 * x 6 + (-4) * x 2 * x 5 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_5]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_1_6 (x : VecR) : cmEntry cm6 x 1 6 =
    (2) * x 0 * x 4 + (12) * x 3 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_6]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_1_7 (x : VecR) : cmEntry cm6 x 1 7 =
    (-4) * x 1 * x 4 + (-12) * x 2 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_1, star_coord_7]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_4_4 (x : VecR) : cmEntry cm6 x 4 4 =
    (2) * x 0 * x 3 + (-2) * x 1 * x 2 + (2) * x 4 * x 7 + (-2) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_4_5 (x : VecR) : cmEntry cm6 x 4 5 =
    (2) * x 0 * x 2 + (4) * x 1 * x 3 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_5]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_4_6 (x : VecR) : cmEntry cm6 x 4 6 =
    (2) * x 4 * x 5 + (6) * x 6 * x 7 := by
  unfold cmEntry
  rw [star_add_right, star_coord_4, star_coord_6]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem entry_cm6_5_5 (x : VecR) : cmEntry cm6 x 5 5 =
    (-4) * x 0 * x 3 + (4) * x 1 * x 2 + (4) * x 4 * x 7 + (-4) * x 5 * x 6 := by
  unfold cmEntry
  rw [star_add_right, star_coord_5]
  norm_num [cm6, Pi.add_apply, Fin.isValue]
  <;> ring

theorem product_mpm_0_1 (x y : VecR) (a b : ℝ) (hb : b ≠ 0)
    (h2 : ∀ v, a * cm2 (star y v) = (-1 : ℝ) * b * cm2 (star x v))
    (h3 : ∀ v, a * cm3 (star y v) = (1 : ℝ) * b * cm3 (star x v))
    (h4 : ∀ v, a * cm6 (star y v) = (-1 : ℝ) * b * cm6 (star x v)) : x 0 * x 1 = 0 := by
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


end
end DesertOctavian.V205
