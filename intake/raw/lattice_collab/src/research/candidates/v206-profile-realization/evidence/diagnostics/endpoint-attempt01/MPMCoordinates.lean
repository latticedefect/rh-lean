import CrossShellSupport

/-! Necessary coordinate identities for the specified actual (-,+,-) CM
transport. External coefficient calculations are not proof premises. -/
namespace DesertOctavian.V206
noncomputable section

open V205

def inA (x : VecR) : Prop := x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0
def inB (x : VecR) : Prop := x 0 = 0 ∧ x 3 = 0 ∧ x 6 = 0 ∧ x 7 = 0

def diagA (x : VecR) : Fin 4 → ℝ :=
  ![2*x 0, 2*x 7, 2*x 6+4*x 3, 2*x 6-2*x 3]
def diagB (x : VecR) : Fin 4 → ℝ :=
  ![2*x 1+2*x 5, 2*x 1-2*x 5, 3*x 2+x 4, x 4-x 2]

theorem mpm_support (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : linkedTransport x y a b false true) :
    (inA x ∨ inB x) ∧ (inA y ∨ inB y) := by
  have hs := linkedTransport_support x y a b (ne_of_gt ha) (ne_of_gt hb) false true h
  simpa [signSupport, supportCut, inA, inB, or_comm] using hs

theorem norm_diagA (x : VecR) (hx : inA x) :
    4 * normSq x = (diagA x 0)^2 + 6*(diagA x 1)^2 +
      (diagA x 2)^2 + 2*(diagA x 3)^2 := by
  rcases hx with ⟨h1, h2, h4, h5⟩
  simp only [normSq, diagA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h1, h2, h4, h5]
  ring

theorem norm_diagB (x : VecR) (hx : inB x) :
    4 * normSq x = (diagB x 0)^2 + (diagB x 1)^2 +
      (diagB x 2)^2 + 3*(diagB x 3)^2 := by
  rcases hx with ⟨h0, h3, h6, h7⟩
  simp only [normSq, diagB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h0, h3, h6, h7]
  ring

/-- This entry reads opposite signs of the positive physical norm on the cuts. -/
theorem entry_cm3_0_2 (x : VecR) : cmEntry cm3 x 0 2 =
    x 0^2 - 2*x 1^2 - 3*x 2^2 + 6*x 3^2 - x 4^2 -
      2*x 5^2 + 3*x 6^2 + 6*x 7^2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_2]
  simp only [cm3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm3_0_2_inA (x : VecR) (hx : inA x) :
    cmEntry cm3 x 0 2 = normSq x := by
  rcases hx with ⟨h1, h2, h4, h5⟩
  simp only [entry_cm3_0_2, normSq, h1, h2, h4, h5]
  ring

theorem entry_cm3_0_2_inB (x : VecR) (hx : inB x) :
    cmEntry cm3 x 0 2 = -normSq x := by
  rcases hx with ⟨h0, h3, h6, h7⟩
  simp only [entry_cm3_0_2, normSq, h0, h3, h6, h7]
  ring

theorem mpm_not_AB (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxpos : 0 < normSq x) (hx : inA x) (hy : inB y)
    (h : linkedTransport x y a b false true) : False := by
  have ht := entry_transport cm3 x y a b 1 (fun v => (h v).2.1) 0 2
  rw [entry_cm3_0_2_inA x hx, entry_cm3_0_2_inB y hy] at ht
  have hleft : a * (-normSq y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (neg_nonpos.mpr (normSq_nonneg y))
  have hright : 0 < b * normSq x := mul_pos hb hxpos
  linarith

theorem mpm_not_BA (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxpos : 0 < normSq x) (hx : inB x) (hy : inA y)
    (h : linkedTransport x y a b false true) : False := by
  have ht := entry_transport cm3 x y a b 1 (fun v => (h v).2.1) 0 2
  rw [entry_cm3_0_2_inB x hx, entry_cm3_0_2_inA y hy] at ht
  have hleft : 0 ≤ a * normSq y := mul_nonneg ha.le (normSq_nonneg y)
  have hright : b * (-normSq x) < 0 := mul_neg_of_pos_of_neg hb (neg_neg_of_pos hxpos)
  linarith

theorem mpm_raw_crossA (x y : VecR) (a b : ℝ)
    (hx : inA x) (hy : inA y)
    (h : linkedTransport x y a b false true) :
    a * y 0 * y 3 = -b * x 0 * x 3 ∧
    a * y 0 * y 6 = -b * x 0 * x 6 ∧
    a * y 7 * y 3 = -b * x 7 * x 3 ∧
    a * y 7 * y 6 = -b * x 7 * x 6 := by
  rcases hx with ⟨hx1, hx2, hx4, hx5⟩
  rcases hy with ⟨hy1, hy2, hy4, hy5⟩
  have z0 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 2
  have z1 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 7
  have z2 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 5
  have z3 := entry_transport cm6 x y a b (-1) (fun v => by simpa using (h v).2.2) 0 2
  simp only [entry_cm2_0_2, entry_cm2_0_7, entry_cm2_0_5, entry_cm6_0_2, hx1, hx2, hx4, hx5, hy1, hy2, hy4, hy5] at z0 z1 z2 z3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / (6 : ℝ)) * z0
  · linear_combination (1 / (6 : ℝ)) * z1
  · linear_combination (1 / (-12 : ℝ)) * z2
  · linear_combination (1 / (6 : ℝ)) * z3

theorem mpm_cross_diagA (x y : VecR) (a b : ℝ)
    (hx : inA x) (hy : inA y)
    (h : linkedTransport x y a b false true) :
    a * diagA y 0 * diagA y 2 = -b * diagA x 0 * diagA x 2 ∧
    a * diagA y 0 * diagA y 3 = -b * diagA x 0 * diagA x 3 ∧
    a * diagA y 1 * diagA y 2 = -b * diagA x 1 * diagA x 2 ∧
    a * diagA y 1 * diagA y 3 = -b * diagA x 1 * diagA x 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := mpm_raw_crossA x y a b hx hy h
  simp only [diagA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (8) * h0 + (4) * h1
  · linear_combination (-4) * h0 + (4) * h1
  · linear_combination (8) * h2 + (4) * h3
  · linear_combination (-4) * h2 + (4) * h3

theorem mpm_raw_crossB (x y : VecR) (a b : ℝ)
    (hx : inB x) (hy : inB y)
    (h : linkedTransport x y a b false true) :
    a * y 1 * y 2 = -b * x 1 * x 2 ∧
    a * y 1 * y 4 = -b * x 1 * x 4 ∧
    a * y 5 * y 2 = -b * x 5 * x 2 ∧
    a * y 5 * y 4 = -b * x 5 * x 4 := by
  rcases hx with ⟨hx0, hx3, hx6, hx7⟩
  rcases hy with ⟨hy0, hy3, hy6, hy7⟩
  have z0 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 2
  have z1 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 4
  have z2 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 6
  have z3 := entry_transport cm6 x y a b (-1) (fun v => by simpa using (h v).2.2) 0 2
  simp only [entry_cm2_0_2, entry_cm2_0_4, entry_cm2_0_6, entry_cm6_0_2, hx0, hx3, hx6, hx7, hy0, hy3, hy6, hy7] at z0 z1 z2 z3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / (-6 : ℝ)) * z0
  · linear_combination (1 / (-2 : ℝ)) * z1
  · linear_combination (1 / (-6 : ℝ)) * z2
  · linear_combination (1 / (-2 : ℝ)) * z3

theorem mpm_cross_diagB (x y : VecR) (a b : ℝ)
    (hx : inB x) (hy : inB y)
    (h : linkedTransport x y a b false true) :
    a * diagB y 0 * diagB y 2 = -b * diagB x 0 * diagB x 2 ∧
    a * diagB y 0 * diagB y 3 = -b * diagB x 0 * diagB x 3 ∧
    a * diagB y 1 * diagB y 2 = -b * diagB x 1 * diagB x 2 ∧
    a * diagB y 1 * diagB y 3 = -b * diagB x 1 * diagB x 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := mpm_raw_crossB x y a b hx hy h
  simp only [diagB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (6) * h0 + (2) * h1 + (6) * h2 + (2) * h3
  · linear_combination (-2) * h0 + (2) * h1 + (-2) * h2 + (2) * h3
  · linear_combination (6) * h0 + (2) * h1 + (-6) * h2 + (-2) * h3
  · linear_combination (-2) * h0 + (2) * h1 + (2) * h2 + (-2) * h3

end
end DesertOctavian.V206
