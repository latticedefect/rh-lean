import CrossShellSupport

/-! Necessary real-coordinate identities for the actual (-,-,+) linked
transport. External coefficient certificates are not proof premises. -/
namespace DesertOctavian.V208
noncomputable section

open V205

def inA (x : VecR) : Prop := x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 6 = 0
def inB (x : VecR) : Prop := x 0 = 0 ∧ x 1 = 0 ∧ x 5 = 0 ∧ x 7 = 0

def splitA (x : VecR) : Fin 4 → ℝ :=
  ![x 0, 2*x 7, 2*x 1+2*x 5, 2*x 1-2*x 5]
def splitB (x : VecR) : Fin 4 → ℝ :=
  ![3*x 2+x 4, x 4-3*x 2, 2*x 6+4*x 3, 2*x 6-2*x 3]

theorem mmp_support (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : linkedTransport x y a b false false) :
    (inA x ∨ inB x) ∧ (inA y ∨ inB y) := by
  have hs := linkedTransport_support x y a b (ne_of_gt ha) (ne_of_gt hb) false false h
  simpa [signSupport, supportCut, inA, inB, or_comm] using hs

theorem norm_splitA (x : VecR) (hx : inA x) :
    4 * normSq x = 4*(splitA x 0)^2 + 6*(splitA x 1)^2 +
      (splitA x 2)^2 + (splitA x 3)^2 := by
  rcases hx with ⟨h2, h3, h4, h6⟩
  simp only [normSq, splitA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h2, h3, h4, h6]
  ring

theorem norm_splitB (x : VecR) (hx : inB x) :
    12 * normSq x = 4*((splitB x 0)^2 + splitB x 0 * splitB x 1 +
      (splitB x 1)^2) + 3*(splitB x 2)^2 + 6*(splitB x 3)^2 := by
  rcases hx with ⟨h0, h1, h5, h7⟩
  simp only [normSq, splitB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h0, h1, h5, h7]
  ring

/-- This actual CM entry is the norm with opposite signs on the two cuts. -/
theorem entry_cm6_0_3 (x : VecR) : cmEntry cm6 x 0 3 =
    x 0^2 + 2*x 1^2 - 3*x 2^2 - 6*x 3^2 - x 4^2 +
      2*x 5^2 - 3*x 6^2 + 6*x 7^2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_3]
  simp only [cm6, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm6_0_3_inA (x : VecR) (hx : inA x) :
    cmEntry cm6 x 0 3 = normSq x := by
  rcases hx with ⟨h2, h3, h4, h6⟩
  simp only [entry_cm6_0_3, normSq, h2, h3, h4, h6]
  ring

theorem entry_cm6_0_3_inB (x : VecR) (hx : inB x) :
    cmEntry cm6 x 0 3 = -normSq x := by
  rcases hx with ⟨h0, h1, h5, h7⟩
  simp only [entry_cm6_0_3, normSq, h0, h1, h5, h7]
  ring

theorem mmp_not_AB (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxpos : 0 < normSq x) (hx : inA x) (hy : inB y)
    (h : linkedTransport x y a b false false) : False := by
  have ht := entry_transport cm6 x y a b 1 (fun v => by simpa using (h v).2.2) 0 3
  rw [entry_cm6_0_3_inA x hx, entry_cm6_0_3_inB y hy] at ht
  have hleft : a * (-normSq y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.le (neg_nonpos.mpr (normSq_nonneg y))
  have hright : 0 < b * normSq x := mul_pos hb hxpos
  linarith

theorem mmp_not_BA (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxpos : 0 < normSq x) (hx : inB x) (hy : inA y)
    (h : linkedTransport x y a b false false) : False := by
  have ht := entry_transport cm6 x y a b 1 (fun v => by simpa using (h v).2.2) 0 3
  rw [entry_cm6_0_3_inB x hx, entry_cm6_0_3_inA y hy] at ht
  have hleft : 0 ≤ a * normSq y := mul_nonneg ha.le (normSq_nonneg y)
  have hright : b * (-normSq x) < 0 := mul_neg_of_pos_of_neg hb (neg_neg_of_pos hxpos)
  linarith

theorem mmp_raw_crossA (x y : VecR) (a b : ℝ)
    (hx : inA x) (hy : inA y)
    (h : linkedTransport x y a b false false) :
    a * y 0 * y 1 = -b * x 0 * x 1 ∧
    a * y 0 * y 5 = -b * x 0 * x 5 ∧
    a * y 7 * y 1 = -b * x 7 * x 1 ∧
    a * y 7 * y 5 = -b * x 7 * x 5 := by
  rcases hx with ⟨hx2, hx3, hx4, hx6⟩
  rcases hy with ⟨hy2, hy3, hy4, hy6⟩
  have z0 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 0
  have z1 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 4
  have z2 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 7
  have z3 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 3
  simp only [entry_cm2_0_0, entry_cm2_0_4, entry_cm2_0_7, entry_cm2_0_3,
    hx2, hx3, hx4, hx6, hy2, hy3, hy4, hy6] at z0 z1 z2 z3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / (2 : ℝ)) * z0
  · linear_combination (1 / (2 : ℝ)) * z1
  · linear_combination (1 / (-12 : ℝ)) * z2
  · linear_combination (1 / (12 : ℝ)) * z3

theorem mmp_cross_splitA (x y : VecR) (a b : ℝ)
    (hx : inA x) (hy : inA y)
    (h : linkedTransport x y a b false false) :
    a * splitA y 0 * splitA y 2 = -b * splitA x 0 * splitA x 2 ∧
    a * splitA y 0 * splitA y 3 = -b * splitA x 0 * splitA x 3 ∧
    a * splitA y 1 * splitA y 2 = -b * splitA x 1 * splitA x 2 ∧
    a * splitA y 1 * splitA y 3 = -b * splitA x 1 * splitA x 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := mmp_raw_crossA x y a b hx hy h
  simp only [splitA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 2 * h0 + 2 * h1
  · linear_combination 2 * h0 - 2 * h1
  · linear_combination 4 * h2 + 4 * h3
  · linear_combination 4 * h2 - 4 * h3

theorem mmp_raw_crossB (x y : VecR) (a b : ℝ)
    (hx : inB x) (hy : inB y)
    (h : linkedTransport x y a b false false) :
    a * y 2 * y 3 = -b * x 2 * x 3 ∧
    a * y 2 * y 6 = -b * x 2 * x 6 ∧
    a * y 4 * y 3 = -b * x 4 * x 3 ∧
    a * y 4 * y 6 = -b * x 4 * x 6 := by
  rcases hx with ⟨hx0, hx1, hx5, hx7⟩
  rcases hy with ⟨hy0, hy1, hy5, hy7⟩
  have z0 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 0
  have z1 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 5
  have z2 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 6
  have z3 := entry_transport cm2 x y a b (-1) (fun v => (h v).1) 0 3
  simp only [entry_cm2_0_0, entry_cm2_0_5, entry_cm2_0_6, entry_cm2_0_3,
    hx0, hx1, hx5, hx7, hy0, hy1, hy5, hy7] at z0 z1 z2 z3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / (6 : ℝ)) * z0
  · linear_combination (1 / (6 : ℝ)) * z1
  · linear_combination (1 / (6 : ℝ)) * z2
  · linear_combination (1 / (-6 : ℝ)) * z3

theorem mmp_cross_splitB (x y : VecR) (a b : ℝ)
    (hx : inB x) (hy : inB y)
    (h : linkedTransport x y a b false false) :
    a * splitB y 0 * splitB y 2 = -b * splitB x 0 * splitB x 2 ∧
    a * splitB y 0 * splitB y 3 = -b * splitB x 0 * splitB x 3 ∧
    a * splitB y 1 * splitB y 2 = -b * splitB x 1 * splitB x 2 ∧
    a * splitB y 1 * splitB y 3 = -b * splitB x 1 * splitB x 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := mmp_raw_crossB x y a b hx hy h
  simp only [splitB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 12 * h0 + 6 * h1 + 4 * h2 + 2 * h3
  · linear_combination -6 * h0 + 6 * h1 - 2 * h2 + 2 * h3
  · linear_combination -12 * h0 - 6 * h1 + 4 * h2 + 2 * h3
  · linear_combination 6 * h0 - 6 * h1 - 2 * h2 + 2 * h3

end
end DesertOctavian.V208
