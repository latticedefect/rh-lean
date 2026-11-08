import PositiveRecovery
import FeatureFiber

namespace DesertOctavian.V209
noncomputable section

theorem inPlane_cm2 (r : Fin 4) (x v : VecR) (hx : inPlane r x) :
    cm2 (star x v) = ![1, -1, 1, -1] r * normSq x * cm2 v := by
  fin_cases r
  · change cm2 (star x v) = (1 : ℝ) * normSq x * cm2 v
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    simp only [cm2, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h1, h2, h3, h4, h5, h6]
    ring
  · change cm2 (star x v) = (-1 : ℝ) * normSq x * cm2 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm2, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h2, h3, h4, h6, h7]
    ring
  · change cm2 (star x v) = (1 : ℝ) * normSq x * cm2 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm2, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h1, h3, h5, h6, h7]
    ring
  · change cm2 (star x v) = (-1 : ℝ) * normSq x * cm2 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm2, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h1, h2, h4, h5, h7]
    ring

theorem inPlane_cm3 (r : Fin 4) (x v : VecR) (hx : inPlane r x) :
    cm3 (star x v) = ![1, -1, -1, 1] r * normSq x * cm3 v := by
  fin_cases r
  · change cm3 (star x v) = (1 : ℝ) * normSq x * cm3 v
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    simp only [cm3, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h1, h2, h3, h4, h5, h6]
    ring
  · change cm3 (star x v) = (-1 : ℝ) * normSq x * cm3 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm3, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h2, h3, h4, h6, h7]
    ring
  · change cm3 (star x v) = (-1 : ℝ) * normSq x * cm3 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm3, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h1, h3, h5, h6, h7]
    ring
  · change cm3 (star x v) = (1 : ℝ) * normSq x * cm3 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm3, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h1, h2, h4, h5, h7]
    ring

theorem inPlane_cm6 (r : Fin 4) (x v : VecR) (hx : inPlane r x) :
    cm6 (star x v) = ![1, 1, -1, -1] r * normSq x * cm6 v := by
  fin_cases r
  · change cm6 (star x v) = (1 : ℝ) * normSq x * cm6 v
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    simp only [cm6, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h1, h2, h3, h4, h5, h6]
    ring
  · change cm6 (star x v) = (1 : ℝ) * normSq x * cm6 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm6, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h2, h3, h4, h6, h7]
    ring
  · change cm6 (star x v) = (-1 : ℝ) * normSq x * cm6 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h3 : x 3 = 0 := hx 3 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h6 : x 6 = 0 := hx 6 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm6, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h1, h3, h5, h6, h7]
    ring
  · change cm6 (star x v) = (-1 : ℝ) * normSq x * cm6 v
    have h0 : x 0 = 0 := hx 0 (by decide)
    have h1 : x 1 = 0 := hx 1 (by decide)
    have h2 : x 2 = 0 := hx 2 (by decide)
    have h4 : x 4 = 0 := hx 4 (by decide)
    have h5 : x 5 = 0 := hx 5 (by decide)
    have h7 : x 7 = 0 := hx 7 (by decide)
    simp only [cm6, star, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0, h1, h2, h4, h5, h7]
    ring

theorem samePlane_positive_transport (x y : VecR) (h : samePlane x y) :
    V205.linkedTransport x y (normSq x) (normSq y) true true := by
  obtain ⟨r, hx, hy⟩ := h
  intro v
  simp only [if_true, one_mul]
  rw [inPlane_cm2 r y v hy, inPlane_cm2 r x v hx,
    inPlane_cm3 r y v hy, inPlane_cm3 r x v hx,
    inPlane_cm6 r y v hy, inPlane_cm6 r x v hx]
  constructor
  · ring
  constructor <;> ring

theorem proportional_positive_transport (x : VecR) (c : ℝ) :
    V205.linkedTransport x (c • x) (normSq x) (normSq (c • x)) true true := by
  intro v
  simp only [if_true, one_mul, star_smul_left, normSq_smul, cm2_smul, cm3_smul, cm6_smul]
  constructor
  · ring
  constructor <;> ring

/-- The full all-positive linked CM fiber over real positive-norm lifts. -/
theorem actual_all_positive_fiber_iff (x y : VecR)
    (hx : 0 < normSq x) (hy : 0 < normSq y) :
    V205.linkedTransport x y (normSq x) (normSq y) true true ↔
      (∃ c : ℝ, c ≠ 0 ∧ y = c • x) ∨ samePlane x y := by
  constructor
  · intro h
    have hf := positive_features x y (normSq x) (normSq y) h (mul_comm _ _)
    rcases feature_fiber x y (normSq x) (normSq y) hx hy hx hf with hc | hp
    · obtain ⟨c, hc, he, _⟩ := hc
      exact Or.inl ⟨c, hc, he⟩
    · exact Or.inr hp
  · rintro (⟨c, _hc, rfl⟩ | hp)
    · exact proportional_positive_transport x c
    · exact samePlane_positive_transport x y hp

/-- The scalar in a proportional fiber has the exact norm-square ratio. -/
theorem proportional_norm_ratio (x y : VecR) (c : ℝ)
    (h : y = c • x) : normSq y = c ^ 2 * normSq x := by
  rw [h, normSq_smul]

end
end DesertOctavian.V209
