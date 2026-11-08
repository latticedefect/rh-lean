import CrossShellSupport

/-! Necessary real-coordinate identities for the actual (+,-,-) linked
transport. External coefficient certificates are not proof premises. -/
namespace DesertOctavian.V207
noncomputable section

open V205

def inA (x : VecR) : Prop := x 1 = 0 ∧ x 3 = 0 ∧ x 5 = 0 ∧ x 6 = 0
def inB (x : VecR) : Prop := x 0 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 7 = 0

def splitA (x : VecR) : Fin 4 → ℝ :=
  ![x 0, 3*x 7, 3*x 2+x 4, x 4-3*x 2]
def splitB (x : VecR) : Fin 4 → ℝ :=
  ![2*x 1+2*x 5, 2*x 1-2*x 5, 2*x 6+4*x 3, 2*x 6-2*x 3]

theorem pmm_support (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : linkedTransport x y a b true false) :
    (inA x ∨ inB x) ∧ (inA y ∨ inB y) := by
  have hs := linkedTransport_support x y a b (ne_of_gt ha) (ne_of_gt hb) true false h
  simpa [signSupport, supportCut, inA, inB, or_comm] using hs

theorem norm_splitA (x : VecR) (hx : inA x) :
    3 * normSq x = 3*(splitA x 0)^2 + 2*(splitA x 1)^2 +
      (splitA x 2)^2 + splitA x 2 * splitA x 3 + (splitA x 3)^2 := by
  rcases hx with ⟨h1, h3, h5, h6⟩
  simp only [normSq, splitA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h1, h3, h5, h6]
  ring

theorem norm_splitB (x : VecR) (hx : inB x) :
    4 * normSq x = (splitB x 0)^2 + (splitB x 1)^2 +
      (splitB x 2)^2 + 2*(splitB x 3)^2 := by
  rcases hx with ⟨h0, h2, h4, h7⟩
  simp only [normSq, splitB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h0, h2, h4, h7]
  ring

/-- This actual CM entry is the norm with opposite signs on the two cuts. -/
theorem entry_cm2_0_1 (x : VecR) : cmEntry cm2 x 0 1 =
    x 0^2 - 2*x 1^2 + 3*x 2^2 - 6*x 3^2 + x 4^2 -
      2*x 5^2 - 3*x 6^2 + 6*x 7^2 := by
  unfold cmEntry
  rw [star_add_right, star_coord_0, star_coord_1]
  simp only [cm2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem entry_cm2_0_1_inA (x : VecR) (hx : inA x) :
    cmEntry cm2 x 0 1 = normSq x := by
  rcases hx with ⟨h1, h3, h5, h6⟩
  simp only [entry_cm2_0_1, normSq, h1, h3, h5, h6]
  ring

theorem entry_cm2_0_1_inB (x : VecR) (hx : inB x) :
    cmEntry cm2 x 0 1 = -normSq x := by
  rcases hx with ⟨h0, h2, h4, h7⟩
  simp only [entry_cm2_0_1, normSq, h0, h2, h4, h7]
  ring

theorem pmm_not_AB (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxpos : 0 < normSq x) (hx : inA x) (hy : inB y)
    (h : linkedTransport x y a b true false) : False := by
  have ht := entry_transport cm2 x y a b 1 (fun v => (h v).1) 0 1
  rw [entry_cm2_0_1_inA x hx, entry_cm2_0_1_inB y hy] at ht
  have hleft : a * (-normSq y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.le (neg_nonpos.mpr (normSq_nonneg y))
  have hright : 0 < b * normSq x := mul_pos hb hxpos
  linarith

theorem pmm_not_BA (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hxpos : 0 < normSq x) (hx : inB x) (hy : inA y)
    (h : linkedTransport x y a b true false) : False := by
  have ht := entry_transport cm2 x y a b 1 (fun v => (h v).1) 0 1
  rw [entry_cm2_0_1_inB x hx, entry_cm2_0_1_inA y hy] at ht
  have hleft : 0 ≤ a * normSq y := mul_nonneg ha.le (normSq_nonneg y)
  have hright : b * (-normSq x) < 0 := mul_neg_of_pos_of_neg hb (neg_neg_of_pos hxpos)
  linarith

theorem pmm_raw_crossA (x y : VecR) (a b : ℝ)
    (hx : inA x) (hy : inA y)
    (h : linkedTransport x y a b true false) :
    a * y 0 * y 2 = -b * x 0 * x 2 ∧
    a * y 0 * y 4 = -b * x 0 * x 4 ∧
    a * y 7 * y 2 = -b * x 7 * x 2 ∧
    a * y 7 * y 4 = -b * x 7 * x 4 := by
  rcases hx with ⟨hx1, hx3, hx5, hx6⟩
  rcases hy with ⟨hy1, hy3, hy5, hy6⟩
  have z0 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 0
  have z1 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 6
  have z2 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 7
  have z3 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 1
  simp only [entry_cm3_0_0, entry_cm3_0_6, entry_cm3_0_7, entry_cm3_0_1,
    hx1, hx3, hx5, hx6, hy1, hy3, hy5, hy6] at z0 z1 z2 z3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / (2 : ℝ)) * z0
  · linear_combination (1 / (2 : ℝ)) * z1
  · linear_combination (1 / (-12 : ℝ)) * z2
  · linear_combination (1 / (4 : ℝ)) * z3

theorem pmm_cross_splitA (x y : VecR) (a b : ℝ)
    (hx : inA x) (hy : inA y)
    (h : linkedTransport x y a b true false) :
    a * splitA y 0 * splitA y 2 = -b * splitA x 0 * splitA x 2 ∧
    a * splitA y 0 * splitA y 3 = -b * splitA x 0 * splitA x 3 ∧
    a * splitA y 1 * splitA y 2 = -b * splitA x 1 * splitA x 2 ∧
    a * splitA y 1 * splitA y 3 = -b * splitA x 1 * splitA x 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := pmm_raw_crossA x y a b hx hy h
  simp only [splitA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 3 * h0 + h1
  · linear_combination -3 * h0 + h1
  · linear_combination 9 * h2 + 3 * h3
  · linear_combination -9 * h2 + 3 * h3

theorem pmm_raw_crossB (x y : VecR) (a b : ℝ)
    (hx : inB x) (hy : inB y)
    (h : linkedTransport x y a b true false) :
    a * y 1 * y 3 = -b * x 1 * x 3 ∧
    a * y 1 * y 6 = -b * x 1 * x 6 ∧
    a * y 5 * y 3 = -b * x 5 * x 3 ∧
    a * y 5 * y 6 = -b * x 5 * x 6 := by
  rcases hx with ⟨hx0, hx2, hx4, hx7⟩
  rcases hy with ⟨hy0, hy2, hy4, hy7⟩
  have z0 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 0
  have z1 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 5
  have z2 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 4
  have z3 := entry_transport cm3 x y a b (-1) (fun v => (h v).2.1) 0 1
  simp only [entry_cm3_0_0, entry_cm3_0_5, entry_cm3_0_4, entry_cm3_0_1,
    hx0, hx2, hx4, hx7, hy0, hy2, hy4, hy7] at z0 z1 z2 z3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / (4 : ℝ)) * z0
  · linear_combination (1 / (4 : ℝ)) * z1
  · linear_combination (1 / (4 : ℝ)) * z2
  · linear_combination (1 / (-4 : ℝ)) * z3

theorem pmm_cross_splitB (x y : VecR) (a b : ℝ)
    (hx : inB x) (hy : inB y)
    (h : linkedTransport x y a b true false) :
    a * splitB y 0 * splitB y 2 = -b * splitB x 0 * splitB x 2 ∧
    a * splitB y 0 * splitB y 3 = -b * splitB x 0 * splitB x 3 ∧
    a * splitB y 1 * splitB y 2 = -b * splitB x 1 * splitB x 2 ∧
    a * splitB y 1 * splitB y 3 = -b * splitB x 1 * splitB x 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := pmm_raw_crossB x y a b hx hy h
  simp only [splitB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 8 * h0 + 4 * h1 + 8 * h2 + 4 * h3
  · linear_combination -4 * h0 + 4 * h1 - 4 * h2 + 4 * h3
  · linear_combination 8 * h0 + 4 * h1 - 8 * h2 - 4 * h3
  · linear_combination -4 * h0 + 4 * h1 + 4 * h2 - 4 * h3

end
end DesertOctavian.V207
