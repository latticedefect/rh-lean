import ModulusGeometry

namespace DesertOctavian.V150
open V149

/-- The original PB real unit axis. -/
def realAxis : VecR := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- The original PB imaginary unit axis. -/
def imagAxis : VecR := ![0, 0, 0, 0, 1, 0, 0, 0]

theorem placeReal_realAxis (p : Place) : placeReal p realAxis = 1 := by
  simp [placeReal, realAxis]

theorem placeImag_realAxis (p : Place) : placeImag p realAxis = 0 := by
  simp [placeImag, realAxis]

theorem placeReal_imagAxis (p : Place) : placeReal p imagAxis = 0 := by
  simp [placeReal, imagAxis]

theorem placeImag_imagAxis (p : Place) : placeImag p imagAxis = 1 := by
  simp [placeImag, imagAxis]

theorem placeModulus_eq_parts (p : Place) (y : VecR) :
    placeModulus p y = (placeReal p y) ^ 2 + (placeImag p y) ^ 2 := rfl

/-- The second unit column perpendicular to the first has one global orientation. -/
theorem orthonormal_columns_orientation (A B C D : ℝ)
    (hfirst : A ^ 2 + B ^ 2 = 1) (hsecond : C ^ 2 + D ^ 2 = 1)
    (horth : A * C + B * D = 0) :
    ∃ k : Bool, C = -(if k then (1 : ℝ) else -1) * B ∧
      D = (if k then (1 : ℝ) else -1) * A := by
  have hdet : (A * D - B * C) ^ 2 = 1 := by
    calc
      (A * D - B * C) ^ 2 =
          (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) - (A * C + B * D) ^ 2 := by ring
      _ = 1 := by rw [hfirst, hsecond, horth]; norm_num
  have hC : C = -(A * D - B * C) * B := by
    linear_combination -C * hfirst + A * horth
  have hD : D = (A * D - B * C) * A := by
    linear_combination -D * hfirst + B * horth
  have hprod : ((A * D - B * C) - 1) * ((A * D - B * C) + 1) = 0 := by
    nlinarith only [hdet]
  rcases mul_eq_zero.mp hprod with hpos | hneg
  · have h : A * D - B * C = 1 := by linarith
    exact ⟨true, by simpa only [h, ↓reduceIte] using hC,
      by simpa only [h, ↓reduceIte] using hD⟩
  · have h : A * D - B * C = -1 := by linarith
    exact ⟨false, by simpa only [h, Bool.false_eq_true, ↓reduceIte] using hC,
      by simpa only [h, Bool.false_eq_true, ↓reduceIte] using hD⟩

/-- Matching actual moduli forces the target place to factor through the two source parts. -/
theorem matched_place_parts (T : VecR →ₗ[ℝ] VecR) (p : Place)
    (hmatch : ∀ y, placeModulus (true, true) (T y) = placeModulus p y) (y : VecR) :
    placeReal (true, true) (T y) =
        placeReal p y * placeReal (true, true) (T realAxis) +
        placeImag p y * placeReal (true, true) (T imagAxis) ∧
    placeImag (true, true) (T y) =
        placeReal p y * placeImag (true, true) (T realAxis) +
        placeImag p y * placeImag (true, true) (T imagAxis) := by
  let z := y - (placeReal p y) • realAxis - (placeImag p y) • imagAxis
  have hzR : placeReal p z = 0 := by
    simp [z, placeReal_realAxis, placeReal_imagAxis]
  have hzI : placeImag p z = 0 := by
    simp [z, placeImag_realAxis, placeImag_imagAxis]
  have hz : (placeReal (true, true) (T z)) ^ 2 +
      (placeImag (true, true) (T z)) ^ 2 = 0 := by
    rw [← placeModulus_eq_parts, hmatch, placeModulus_eq_parts, hzR, hzI]
    norm_num
  have htR : placeReal (true, true) (T z) = 0 := by
    nlinarith only [hz, sq_nonneg (placeImag (true, true) (T z)),
      sq_nonneg (placeReal (true, true) (T z))]
  have htI : placeImag (true, true) (T z) = 0 := by
    nlinarith only [hz, sq_nonneg (placeImag (true, true) (T z)),
      sq_nonneg (placeReal (true, true) (T z))]
  simp only [z, map_sub, map_smul, smul_eq_mul] at htR htI
  constructor <;> linarith

/-- One fixed rotation or reflection acts on every input at the matched concrete place. -/
theorem matched_place_orientation (T : VecR →ₗ[ℝ] VecR) (p : Place)
    (hmatch : ∀ y, placeModulus (true, true) (T y) = placeModulus p y) :
    (placeReal (true, true) (T realAxis)) ^ 2 +
        (placeImag (true, true) (T realAxis)) ^ 2 = 1 ∧
    ∃ k : Bool, ∀ y : VecR,
      placeReal (true, true) (T y) =
        placeReal (true, true) (T realAxis) * placeReal p y -
          (if k then (1 : ℝ) else -1) * placeImag (true, true) (T realAxis) *
            placeImag p y ∧
      placeImag (true, true) (T y) =
        placeImag (true, true) (T realAxis) * placeReal p y +
          (if k then (1 : ℝ) else -1) * placeReal (true, true) (T realAxis) *
            placeImag p y := by
  have hfirst := hmatch realAxis
  rw [placeModulus_eq_parts, placeModulus_eq_parts, placeReal_realAxis,
    placeImag_realAxis] at hfirst
  norm_num at hfirst
  have hsecond := hmatch imagAxis
  rw [placeModulus_eq_parts, placeModulus_eq_parts, placeReal_imagAxis,
    placeImag_imagAxis] at hsecond
  norm_num at hsecond
  have hsum := hmatch (realAxis + imagAxis)
  simp only [placeModulus_eq_parts, map_add, placeReal_realAxis,
    placeReal_imagAxis, placeImag_realAxis, placeImag_imagAxis] at hsum
  have horth : placeReal (true, true) (T realAxis) *
      placeReal (true, true) (T imagAxis) +
      placeImag (true, true) (T realAxis) * placeImag (true, true) (T imagAxis) = 0 := by
    nlinarith only [hfirst, hsecond, hsum]
  obtain ⟨k, hC, hD⟩ := orthonormal_columns_orientation _ _ _ _ hfirst hsecond horth
  refine ⟨hfirst, k, ?_⟩
  intro y
  obtain ⟨hR, hI⟩ := matched_place_parts T p hmatch y
  rw [hC] at hR
  rw [hD] at hI
  constructor
  · calc
      _ = _ := hR
      _ = _ := by ring
  · calc
      _ = _ := hI
      _ = _ := by ring

end DesertOctavian.V150
