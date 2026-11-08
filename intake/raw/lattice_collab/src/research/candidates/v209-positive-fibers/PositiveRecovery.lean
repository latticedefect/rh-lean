import FeatureDefs
import CrossShellSupport

/-! Exact q+CM recovery from the literal ClockAlgebra product. The external
certificate selects the rational expressions; every equality below is proved
in Lean and no external computation is a premise. -/
namespace DesertOctavian.V209
noncomputable section
open V205

theorem entry_cm2_0_1 (x : VecR) : cmEntry cm2 x 0 1 =
    (1) * x 0 ^ 2 + (-2) * x 1 ^ 2 + (3) * x 2 ^ 2 + (-6) * x 3 ^ 2 + (1) * x 4 ^ 2 + (-2) * x 5 ^ 2 + (-3) * x 6 ^ 2 + (6) * x 7 ^ 2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_1]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_2 (x : VecR) : cmEntry cm3 x 0 2 =
    (1) * x 0 ^ 2 + (-2) * x 1 ^ 2 + (-3) * x 2 ^ 2 + (6) * x 3 ^ 2 + (-1) * x 4 ^ 2 + (-2) * x 5 ^ 2 + (3) * x 6 ^ 2 + (6) * x 7 ^ 2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_2]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_3 (x : VecR) : cmEntry cm6 x 0 3 =
    (1) * x 0 ^ 2 + (2) * x 1 ^ 2 + (-3) * x 2 ^ 2 + (-6) * x 3 ^ 2 + (-1) * x 4 ^ 2 + (2) * x 5 ^ 2 + (-3) * x 6 ^ 2 + (6) * x 7 ^ 2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_3]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem recover_cross_0_1 (x : VecR) : x 0 * x 1 =
    (1 / (8 : ℝ)) * cmEntry cm2 x 0 0 +
      (-1 / (24 : ℝ)) * cmEntry cm2 x 2 2 +
      (-1 / (8 : ℝ)) * cmEntry cm2 x 4 4 +
      (1 / (24 : ℝ)) * cmEntry cm2 x 6 6 := by
  simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6]
  ring

theorem recover_cross_0_2 (x : VecR) : x 0 * x 2 =
    (1 / (12 : ℝ)) * cmEntry cm2 x 0 3 +
      (1 / (12 : ℝ)) * cmEntry cm2 x 4 7 +
      (1 / (4 : ℝ)) * cmEntry cm3 x 0 0 +
      (1 / (4 : ℝ)) * cmEntry cm3 x 4 4 := by
  simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_4_4]
  ring

theorem recover_cross_0_3 (x : VecR) : x 0 * x 3 =
    (1 / (12 : ℝ)) * cmEntry cm2 x 0 2 +
      (1 / (12 : ℝ)) * cmEntry cm2 x 4 6 := by
  simp only [entry_cm2_0_2, entry_cm2_4_6]
  ring

theorem recover_cross_0_4 (x : VecR) : x 0 * x 4 =
    (1 / (4 : ℝ)) * cmEntry cm2 x 0 5 +
      (-1 / (12 : ℝ)) * cmEntry cm2 x 2 7 +
      (1 / (2 : ℝ)) * cmEntry cm3 x 0 6 := by
  simp only [entry_cm2_0_5, entry_cm2_2_7, entry_cm3_0_6]
  ring

theorem recover_cross_0_5 (x : VecR) : x 0 * x 5 =
    (1 / (4 : ℝ)) * cmEntry cm2 x 0 4 +
      (-1 / (12 : ℝ)) * cmEntry cm2 x 2 6 := by
  simp only [entry_cm2_0_4, entry_cm2_2_6]
  ring

theorem recover_cross_0_6 (x : VecR) : x 0 * x 6 =
    (1 / (12 : ℝ)) * cmEntry cm2 x 0 7 +
      (1 / (12 : ℝ)) * cmEntry cm2 x 2 5 := by
  simp only [entry_cm2_0_7, entry_cm2_2_5]
  ring

theorem recover_cross_1_2 (x : VecR) : x 1 * x 2 =
    (-1 / (12 : ℝ)) * cmEntry cm2 x 0 2 +
      (1 / (12 : ℝ)) * cmEntry cm2 x 4 6 := by
  simp only [entry_cm2_0_2, entry_cm2_4_6]
  ring

theorem recover_cross_1_3 (x : VecR) : x 1 * x 3 =
    (-1 / (24 : ℝ)) * cmEntry cm2 x 0 3 +
      (1 / (24 : ℝ)) * cmEntry cm2 x 4 7 +
      (1 / (8 : ℝ)) * cmEntry cm3 x 0 0 +
      (-1 / (8 : ℝ)) * cmEntry cm3 x 4 4 := by
  simp only [entry_cm2_0_3, entry_cm2_4_7, entry_cm3_0_0, entry_cm3_4_4]
  ring

theorem recover_cross_1_4 (x : VecR) : x 1 * x 4 =
    (-1 / (4 : ℝ)) * cmEntry cm2 x 0 4 +
      (-1 / (12 : ℝ)) * cmEntry cm2 x 2 6 := by
  simp only [entry_cm2_0_4, entry_cm2_2_6]
  ring

theorem recover_cross_1_6 (x : VecR) : x 1 * x 6 =
    (1 / (12 : ℝ)) * cmEntry cm2 x 0 6 +
      (-1 / (12 : ℝ)) * cmEntry cm2 x 2 4 +
      (1 / (4 : ℝ)) * cmEntry cm3 x 0 5 := by
  simp only [entry_cm2_0_6, entry_cm2_2_4, entry_cm3_0_5]
  ring

theorem recover_cross_1_7 (x : VecR) : x 1 * x 7 =
    (-1 / (24 : ℝ)) * cmEntry cm2 x 0 7 +
      (1 / (24 : ℝ)) * cmEntry cm2 x 2 5 := by
  simp only [entry_cm2_0_7, entry_cm2_2_5]
  ring

theorem recover_cross_2_3 (x : VecR) : x 2 * x 3 =
    (1 / (24 : ℝ)) * cmEntry cm2 x 0 0 +
      (-1 / (72 : ℝ)) * cmEntry cm2 x 2 2 +
      (1 / (24 : ℝ)) * cmEntry cm2 x 4 4 +
      (-1 / (72 : ℝ)) * cmEntry cm2 x 6 6 := by
  simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6]
  ring

theorem recover_cross_2_5 (x : VecR) : x 2 * x 5 =
    (-1 / (12 : ℝ)) * cmEntry cm2 x 0 6 +
      (-1 / (12 : ℝ)) * cmEntry cm2 x 2 4 := by
  simp only [entry_cm2_0_6, entry_cm2_2_4]
  ring

theorem recover_cross_2_6 (x : VecR) : x 2 * x 6 =
    (1 / (12 : ℝ)) * cmEntry cm2 x 0 5 +
      (-1 / (36 : ℝ)) * cmEntry cm2 x 2 7 := by
  simp only [entry_cm2_0_5, entry_cm2_2_7]
  ring

theorem recover_cross_2_7 (x : VecR) : x 2 * x 7 =
    (1 / (12 : ℝ)) * cmEntry cm2 x 0 4 +
      (-1 / (36 : ℝ)) * cmEntry cm2 x 2 6 +
      (-1 / (12 : ℝ)) * cmEntry cm3 x 0 7 := by
  simp only [entry_cm2_0_4, entry_cm2_2_6, entry_cm3_0_7]
  ring

theorem recover_cross_3_4 (x : VecR) : x 3 * x 4 =
    (1 / (12 : ℝ)) * cmEntry cm2 x 0 6 +
      (-1 / (12 : ℝ)) * cmEntry cm2 x 2 4 := by
  simp only [entry_cm2_0_6, entry_cm2_2_4]
  ring

theorem recover_cross_3_5 (x : VecR) : x 3 * x 5 =
    (-1 / (24 : ℝ)) * cmEntry cm2 x 0 7 +
      (1 / (24 : ℝ)) * cmEntry cm2 x 2 5 +
      (1 / (4 : ℝ)) * cmEntry cm3 x 0 4 := by
  simp only [entry_cm2_0_7, entry_cm2_2_5, entry_cm3_0_4]
  ring

theorem recover_cross_3_7 (x : VecR) : x 3 * x 7 =
    (-1 / (24 : ℝ)) * cmEntry cm2 x 0 5 +
      (-1 / (72 : ℝ)) * cmEntry cm2 x 2 7 := by
  simp only [entry_cm2_0_5, entry_cm2_2_7]
  ring

theorem recover_cross_4_5 (x : VecR) : x 4 * x 5 =
    (1 / (8 : ℝ)) * cmEntry cm2 x 0 0 +
      (1 / (24 : ℝ)) * cmEntry cm2 x 2 2 +
      (-1 / (8 : ℝ)) * cmEntry cm2 x 4 4 +
      (-1 / (24 : ℝ)) * cmEntry cm2 x 6 6 := by
  simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6]
  ring

theorem recover_cross_4_6 (x : VecR) : x 4 * x 6 =
    (-1 / (12 : ℝ)) * cmEntry cm2 x 0 3 +
      (-1 / (12 : ℝ)) * cmEntry cm2 x 4 7 := by
  simp only [entry_cm2_0_3, entry_cm2_4_7]
  ring

theorem recover_cross_4_7 (x : VecR) : x 4 * x 7 =
    (1 / (8 : ℝ)) * cmEntry cm3 x 0 1 +
      (1 / (8 : ℝ)) * cmEntry cm3 x 4 5 := by
  simp only [entry_cm3_0_1, entry_cm3_4_5]
  ring

theorem recover_cross_5_6 (x : VecR) : x 5 * x 6 =
    (-1 / (8 : ℝ)) * cmEntry cm3 x 0 1 +
      (1 / (8 : ℝ)) * cmEntry cm3 x 4 5 := by
  simp only [entry_cm3_0_1, entry_cm3_4_5]
  ring

theorem recover_cross_5_7 (x : VecR) : x 5 * x 7 =
    (1 / (24 : ℝ)) * cmEntry cm2 x 0 3 +
      (-1 / (24 : ℝ)) * cmEntry cm2 x 4 7 := by
  simp only [entry_cm2_0_3, entry_cm2_4_7]
  ring

theorem recover_cross_6_7 (x : VecR) : x 6 * x 7 =
    (1 / (24 : ℝ)) * cmEntry cm2 x 0 0 +
      (1 / (72 : ℝ)) * cmEntry cm2 x 2 2 +
      (1 / (24 : ℝ)) * cmEntry cm2 x 4 4 +
      (1 / (72 : ℝ)) * cmEntry cm2 x 6 6 := by
  simp only [entry_cm2_0_0, entry_cm2_2_2, entry_cm2_4_4, entry_cm2_6_6]
  ring

theorem recover_block_0 (x : VecR) : blockNorm 0 x =
    (1 / (4 : ℝ)) * normSq x +
      (1 / (4 : ℝ)) * cmEntry cm2 x 0 1 +
      (1 / (4 : ℝ)) * cmEntry cm3 x 0 2 +
      (1 / (4 : ℝ)) * cmEntry cm6 x 0 3 := by
  simp only [blockNorm, Matrix.cons_val_zero, normSq, entry_cm2_0_1, entry_cm3_0_2, entry_cm6_0_3]
  ring

theorem recover_block_1 (x : VecR) : blockNorm 1 x =
    (1 / (4 : ℝ)) * normSq x +
      (-1 / (4 : ℝ)) * cmEntry cm2 x 0 1 +
      (-1 / (4 : ℝ)) * cmEntry cm3 x 0 2 +
      (1 / (4 : ℝ)) * cmEntry cm6 x 0 3 := by
  simp only [blockNorm, Matrix.cons_val_zero, Matrix.cons_val_one, normSq, entry_cm2_0_1, entry_cm3_0_2, entry_cm6_0_3]
  ring

theorem recover_block_2 (x : VecR) : blockNorm 2 x =
    (1 / (4 : ℝ)) * normSq x +
      (1 / (4 : ℝ)) * cmEntry cm2 x 0 1 +
      (-1 / (4 : ℝ)) * cmEntry cm3 x 0 2 +
      (-1 / (4 : ℝ)) * cmEntry cm6 x 0 3 := by
  simp only [blockNorm, Matrix.cons_val, normSq, entry_cm2_0_1, entry_cm3_0_2, entry_cm6_0_3]
  ring

theorem recover_block_3 (x : VecR) : blockNorm 3 x =
    (1 / (4 : ℝ)) * normSq x +
      (-1 / (4 : ℝ)) * cmEntry cm2 x 0 1 +
      (1 / (4 : ℝ)) * cmEntry cm3 x 0 2 +
      (-1 / (4 : ℝ)) * cmEntry cm6 x 0 3 := by
  simp only [blockNorm, Matrix.cons_val, normSq, entry_cm2_0_1, entry_cm3_0_2, entry_cm6_0_3]
  ring

private theorem positive_cross_0_1 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 0 * y 1 = b * x 0 * x 1 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 0
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 2
  have h2 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 4
  have h3 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 6 6
  rw [mul_assoc, mul_assoc, recover_cross_0_1, recover_cross_0_1]
  linear_combination (1 / (8 : ℝ)) * h0 + (-1 / (24 : ℝ)) * h1 + (-1 / (8 : ℝ)) * h2 + (1 / (24 : ℝ)) * h3

private theorem positive_cross_0_2 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 0 * y 2 = b * x 0 * x 2 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 3
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 7
  have h2 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 0
  have h3 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 4 4
  rw [mul_assoc, mul_assoc, recover_cross_0_2, recover_cross_0_2]
  linear_combination (1 / (12 : ℝ)) * h0 + (1 / (12 : ℝ)) * h1 + (1 / (4 : ℝ)) * h2 + (1 / (4 : ℝ)) * h3

private theorem positive_cross_0_3 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 0 * y 3 = b * x 0 * x 3 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 2
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 6
  rw [mul_assoc, mul_assoc, recover_cross_0_3, recover_cross_0_3]
  linear_combination (1 / (12 : ℝ)) * h0 + (1 / (12 : ℝ)) * h1

private theorem positive_cross_0_4 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 0 * y 4 = b * x 0 * x 4 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 5
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 7
  have h2 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 6
  rw [mul_assoc, mul_assoc, recover_cross_0_4, recover_cross_0_4]
  linear_combination (1 / (4 : ℝ)) * h0 + (-1 / (12 : ℝ)) * h1 + (1 / (2 : ℝ)) * h2

private theorem positive_cross_0_5 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 0 * y 5 = b * x 0 * x 5 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 4
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 6
  rw [mul_assoc, mul_assoc, recover_cross_0_5, recover_cross_0_5]
  linear_combination (1 / (4 : ℝ)) * h0 + (-1 / (12 : ℝ)) * h1

private theorem positive_cross_0_6 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 0 * y 6 = b * x 0 * x 6 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 7
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 5
  rw [mul_assoc, mul_assoc, recover_cross_0_6, recover_cross_0_6]
  linear_combination (1 / (12 : ℝ)) * h0 + (1 / (12 : ℝ)) * h1

private theorem positive_cross_1_2 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 1 * y 2 = b * x 1 * x 2 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 2
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 6
  rw [mul_assoc, mul_assoc, recover_cross_1_2, recover_cross_1_2]
  linear_combination (-1 / (12 : ℝ)) * h0 + (1 / (12 : ℝ)) * h1

private theorem positive_cross_1_3 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 1 * y 3 = b * x 1 * x 3 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 3
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 7
  have h2 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 0
  have h3 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 4 4
  rw [mul_assoc, mul_assoc, recover_cross_1_3, recover_cross_1_3]
  linear_combination (-1 / (24 : ℝ)) * h0 + (1 / (24 : ℝ)) * h1 + (1 / (8 : ℝ)) * h2 + (-1 / (8 : ℝ)) * h3

private theorem positive_cross_1_4 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 1 * y 4 = b * x 1 * x 4 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 4
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 6
  rw [mul_assoc, mul_assoc, recover_cross_1_4, recover_cross_1_4]
  linear_combination (-1 / (4 : ℝ)) * h0 + (-1 / (12 : ℝ)) * h1

private theorem positive_cross_1_6 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 1 * y 6 = b * x 1 * x 6 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 6
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 4
  have h2 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 5
  rw [mul_assoc, mul_assoc, recover_cross_1_6, recover_cross_1_6]
  linear_combination (1 / (12 : ℝ)) * h0 + (-1 / (12 : ℝ)) * h1 + (1 / (4 : ℝ)) * h2

private theorem positive_cross_1_7 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 1 * y 7 = b * x 1 * x 7 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 7
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 5
  rw [mul_assoc, mul_assoc, recover_cross_1_7, recover_cross_1_7]
  linear_combination (-1 / (24 : ℝ)) * h0 + (1 / (24 : ℝ)) * h1

private theorem positive_cross_2_3 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 2 * y 3 = b * x 2 * x 3 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 0
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 2
  have h2 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 4
  have h3 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 6 6
  rw [mul_assoc, mul_assoc, recover_cross_2_3, recover_cross_2_3]
  linear_combination (1 / (24 : ℝ)) * h0 + (-1 / (72 : ℝ)) * h1 + (1 / (24 : ℝ)) * h2 + (-1 / (72 : ℝ)) * h3

private theorem positive_cross_2_5 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 2 * y 5 = b * x 2 * x 5 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 6
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 4
  rw [mul_assoc, mul_assoc, recover_cross_2_5, recover_cross_2_5]
  linear_combination (-1 / (12 : ℝ)) * h0 + (-1 / (12 : ℝ)) * h1

private theorem positive_cross_2_6 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 2 * y 6 = b * x 2 * x 6 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 5
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 7
  rw [mul_assoc, mul_assoc, recover_cross_2_6, recover_cross_2_6]
  linear_combination (1 / (12 : ℝ)) * h0 + (-1 / (36 : ℝ)) * h1

private theorem positive_cross_2_7 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 2 * y 7 = b * x 2 * x 7 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 4
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 6
  have h2 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 7
  rw [mul_assoc, mul_assoc, recover_cross_2_7, recover_cross_2_7]
  linear_combination (1 / (12 : ℝ)) * h0 + (-1 / (36 : ℝ)) * h1 + (-1 / (12 : ℝ)) * h2

private theorem positive_cross_3_4 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 3 * y 4 = b * x 3 * x 4 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 6
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 4
  rw [mul_assoc, mul_assoc, recover_cross_3_4, recover_cross_3_4]
  linear_combination (1 / (12 : ℝ)) * h0 + (-1 / (12 : ℝ)) * h1

private theorem positive_cross_3_5 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 3 * y 5 = b * x 3 * x 5 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 7
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 5
  have h2 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 4
  rw [mul_assoc, mul_assoc, recover_cross_3_5, recover_cross_3_5]
  linear_combination (-1 / (24 : ℝ)) * h0 + (1 / (24 : ℝ)) * h1 + (1 / (4 : ℝ)) * h2

private theorem positive_cross_3_7 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 3 * y 7 = b * x 3 * x 7 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 5
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 7
  rw [mul_assoc, mul_assoc, recover_cross_3_7, recover_cross_3_7]
  linear_combination (-1 / (24 : ℝ)) * h0 + (-1 / (72 : ℝ)) * h1

private theorem positive_cross_4_5 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 4 * y 5 = b * x 4 * x 5 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 0
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 2
  have h2 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 4
  have h3 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 6 6
  rw [mul_assoc, mul_assoc, recover_cross_4_5, recover_cross_4_5]
  linear_combination (1 / (8 : ℝ)) * h0 + (1 / (24 : ℝ)) * h1 + (-1 / (8 : ℝ)) * h2 + (-1 / (24 : ℝ)) * h3

private theorem positive_cross_4_6 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 4 * y 6 = b * x 4 * x 6 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 3
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 7
  rw [mul_assoc, mul_assoc, recover_cross_4_6, recover_cross_4_6]
  linear_combination (-1 / (12 : ℝ)) * h0 + (-1 / (12 : ℝ)) * h1

private theorem positive_cross_4_7 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 4 * y 7 = b * x 4 * x 7 := by
  have h0 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 1
  have h1 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 4 5
  rw [mul_assoc, mul_assoc, recover_cross_4_7, recover_cross_4_7]
  linear_combination (1 / (8 : ℝ)) * h0 + (1 / (8 : ℝ)) * h1

private theorem positive_cross_5_6 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 5 * y 6 = b * x 5 * x 6 := by
  have h0 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 0 1
  have h1 := entry_transport cm3 x y a b 1
    (fun v => by simpa using (h v).2.1) 4 5
  rw [mul_assoc, mul_assoc, recover_cross_5_6, recover_cross_5_6]
  linear_combination (-1 / (8 : ℝ)) * h0 + (1 / (8 : ℝ)) * h1

private theorem positive_cross_5_7 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 5 * y 7 = b * x 5 * x 7 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 3
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 7
  rw [mul_assoc, mul_assoc, recover_cross_5_7, recover_cross_5_7]
  linear_combination (1 / (24 : ℝ)) * h0 + (-1 / (24 : ℝ)) * h1

private theorem positive_cross_6_7 (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true) :
    a * y 6 * y 7 = b * x 6 * x 7 := by
  have h0 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 0 0
  have h1 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 2 2
  have h2 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 4 4
  have h3 := entry_transport cm2 x y a b 1
    (fun v => by simpa using (h v).1) 6 6
  rw [mul_assoc, mul_assoc, recover_cross_6_7, recover_cross_6_7]
  linear_combination (1 / (24 : ℝ)) * h0 + (1 / (72 : ℝ)) * h1 + (1 / (24 : ℝ)) * h2 + (1 / (72 : ℝ)) * h3

/-- Positive linked signs transport every recovered feature, for arbitrary
real scales. The norm row is explicit; no positivity premise is required. -/
theorem positive_features (x y : VecR) (a b : ℝ)
    (h : linkedTransport x y a b true true)
    (hq : a * normSq y = b * normSq x) : featureTransport x y a b := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij (by decide)).elim
    · exact positive_cross_0_1 x y a b h
    · exact positive_cross_0_2 x y a b h
    · exact positive_cross_0_3 x y a b h
    · exact positive_cross_0_4 x y a b h
    · exact positive_cross_0_5 x y a b h
    · exact positive_cross_0_6 x y a b h
    · exact (hij (by decide)).elim
    · change a * y 1 * y 0 = b * x 1 * x 0
      convert positive_cross_0_1 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · exact positive_cross_1_2 x y a b h
    · exact positive_cross_1_3 x y a b h
    · exact positive_cross_1_4 x y a b h
    · exact (hij (by decide)).elim
    · exact positive_cross_1_6 x y a b h
    · exact positive_cross_1_7 x y a b h
    · change a * y 2 * y 0 = b * x 2 * x 0
      convert positive_cross_0_2 x y a b h using 1 <;> ring
    · change a * y 2 * y 1 = b * x 2 * x 1
      convert positive_cross_1_2 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · exact positive_cross_2_3 x y a b h
    · exact (hij (by decide)).elim
    · exact positive_cross_2_5 x y a b h
    · exact positive_cross_2_6 x y a b h
    · exact positive_cross_2_7 x y a b h
    · change a * y 3 * y 0 = b * x 3 * x 0
      convert positive_cross_0_3 x y a b h using 1 <;> ring
    · change a * y 3 * y 1 = b * x 3 * x 1
      convert positive_cross_1_3 x y a b h using 1 <;> ring
    · change a * y 3 * y 2 = b * x 3 * x 2
      convert positive_cross_2_3 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · exact positive_cross_3_4 x y a b h
    · exact positive_cross_3_5 x y a b h
    · exact (hij (by decide)).elim
    · exact positive_cross_3_7 x y a b h
    · change a * y 4 * y 0 = b * x 4 * x 0
      convert positive_cross_0_4 x y a b h using 1 <;> ring
    · change a * y 4 * y 1 = b * x 4 * x 1
      convert positive_cross_1_4 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · change a * y 4 * y 3 = b * x 4 * x 3
      convert positive_cross_3_4 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · exact positive_cross_4_5 x y a b h
    · exact positive_cross_4_6 x y a b h
    · exact positive_cross_4_7 x y a b h
    · change a * y 5 * y 0 = b * x 5 * x 0
      convert positive_cross_0_5 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · change a * y 5 * y 2 = b * x 5 * x 2
      convert positive_cross_2_5 x y a b h using 1 <;> ring
    · change a * y 5 * y 3 = b * x 5 * x 3
      convert positive_cross_3_5 x y a b h using 1 <;> ring
    · change a * y 5 * y 4 = b * x 5 * x 4
      convert positive_cross_4_5 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · exact positive_cross_5_6 x y a b h
    · exact positive_cross_5_7 x y a b h
    · change a * y 6 * y 0 = b * x 6 * x 0
      convert positive_cross_0_6 x y a b h using 1 <;> ring
    · change a * y 6 * y 1 = b * x 6 * x 1
      convert positive_cross_1_6 x y a b h using 1 <;> ring
    · change a * y 6 * y 2 = b * x 6 * x 2
      convert positive_cross_2_6 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · change a * y 6 * y 4 = b * x 6 * x 4
      convert positive_cross_4_6 x y a b h using 1 <;> ring
    · change a * y 6 * y 5 = b * x 6 * x 5
      convert positive_cross_5_6 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
    · exact positive_cross_6_7 x y a b h
    · exact (hij (by decide)).elim
    · change a * y 7 * y 1 = b * x 7 * x 1
      convert positive_cross_1_7 x y a b h using 1 <;> ring
    · change a * y 7 * y 2 = b * x 7 * x 2
      convert positive_cross_2_7 x y a b h using 1 <;> ring
    · change a * y 7 * y 3 = b * x 7 * x 3
      convert positive_cross_3_7 x y a b h using 1 <;> ring
    · change a * y 7 * y 4 = b * x 7 * x 4
      convert positive_cross_4_7 x y a b h using 1 <;> ring
    · change a * y 7 * y 5 = b * x 7 * x 5
      convert positive_cross_5_7 x y a b h using 1 <;> ring
    · change a * y 7 * y 6 = b * x 7 * x 6
      convert positive_cross_6_7 x y a b h using 1 <;> ring
    · exact (hij (by decide)).elim
  · intro r
    fin_cases r
    · change a * blockNorm 0 y = b * blockNorm 0 x
      rw [recover_block_0, recover_block_0]
      have h0 := entry_transport cm2 x y a b 1
        (fun v => by simpa using (h v).1) 0 1
      have h1 := entry_transport cm3 x y a b 1
        (fun v => by simpa using (h v).2.1) 0 2
      have h2 := entry_transport cm6 x y a b 1
        (fun v => by simpa using (h v).2.2) 0 3
      linear_combination (1 / (4 : ℝ)) * hq + (1 / (4 : ℝ)) * h0 + (1 / (4 : ℝ)) * h1 + (1 / (4 : ℝ)) * h2
    · change a * blockNorm 1 y = b * blockNorm 1 x
      rw [recover_block_1, recover_block_1]
      have h0 := entry_transport cm2 x y a b 1
        (fun v => by simpa using (h v).1) 0 1
      have h1 := entry_transport cm3 x y a b 1
        (fun v => by simpa using (h v).2.1) 0 2
      have h2 := entry_transport cm6 x y a b 1
        (fun v => by simpa using (h v).2.2) 0 3
      linear_combination (1 / (4 : ℝ)) * hq + (-1 / (4 : ℝ)) * h0 + (-1 / (4 : ℝ)) * h1 + (1 / (4 : ℝ)) * h2
    · change a * blockNorm 2 y = b * blockNorm 2 x
      rw [recover_block_2, recover_block_2]
      have h0 := entry_transport cm2 x y a b 1
        (fun v => by simpa using (h v).1) 0 1
      have h1 := entry_transport cm3 x y a b 1
        (fun v => by simpa using (h v).2.1) 0 2
      have h2 := entry_transport cm6 x y a b 1
        (fun v => by simpa using (h v).2.2) 0 3
      linear_combination (1 / (4 : ℝ)) * hq + (1 / (4 : ℝ)) * h0 + (-1 / (4 : ℝ)) * h1 + (-1 / (4 : ℝ)) * h2
    · change a * blockNorm 3 y = b * blockNorm 3 x
      rw [recover_block_3, recover_block_3]
      have h0 := entry_transport cm2 x y a b 1
        (fun v => by simpa using (h v).1) 0 1
      have h1 := entry_transport cm3 x y a b 1
        (fun v => by simpa using (h v).2.1) 0 2
      have h2 := entry_transport cm6 x y a b 1
        (fun v => by simpa using (h v).2.2) 0 3
      linear_combination (1 / (4 : ℝ)) * hq + (-1 / (4 : ℝ)) * h0 + (1 / (4 : ℝ)) * h1 + (-1 / (4 : ℝ)) * h2

end
end DesertOctavian.V209
