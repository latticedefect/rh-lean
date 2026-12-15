import Vendor.Whole.Nov08.LatticeCollab.HurwitzOrder
namespace DesertOctavian.V172
/-- The squared distances to suitable points of the integer and half-integer
cosets have sum at most one quarter, in each rational coordinate. -/
theorem exists_integer_half_distance (x : ℚ) :
    ∃ n m : ℤ, (x - (n : ℚ)) ^ 2 + (x - ((m : ℚ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by
  let n : ℤ := round x
  have hbound : -(1 / 2 : ℚ) ≤ x - (n : ℚ) ∧ x - (n : ℚ) ≤ 1 / 2 :=
    abs_le.mp (abs_sub_round x)
  by_cases hsign : 0 ≤ x - (n : ℚ)
  · refine ⟨n, n, ?_⟩
    nlinarith [mul_nonneg hsign (sub_nonneg.mpr hbound.2)]
  · refine ⟨n, n - 1, ?_⟩
    push_cast
    have hneg : 0 ≤ -(x - (n : ℚ)) := by linarith
    have hpos : 0 ≤ x - (n : ℚ) + 1 / 2 := by linarith [hbound.1]
    nlinarith [mul_nonneg hneg hpos]
/-- Every rational Hamilton quaternion is within squared distance one half
of an actual element of the Hurwitz order. -/
theorem exists_hurwitz_near (x : Q) :
    ∃ h : Q, IsHurwitz h ∧ Quaternion.normSq (x - h) ≤ 1 / 2 := by
  obtain ⟨nr, mr, hr⟩ := exists_integer_half_distance x.re
  obtain ⟨ni, mi, hi⟩ := exists_integer_half_distance x.imI
  obtain ⟨nj, mj, hj⟩ := exists_integer_half_distance x.imJ
  obtain ⟨nk, mk, hk⟩ := exists_integer_half_distance x.imK
  let v : IVec := ![nr, ni, nj, nk]
  let w : IVec := ![mr, mi, mj, mk]
  have hsum : Quaternion.normSq (x - integerQ v) +
      Quaternion.normSq (x - halfQ w) ≤ 1 := by
    -- PORT: the projection lemmas of `integerQ`, `halfQ` (HurwitzOrder), not the definitions; was `simp [Quaternion.normSq_def', integerQ, halfQ, v, w]`
    simp [Quaternion.normSq_def', v, w]
    linarith
  by_cases hint : Quaternion.normSq (x - integerQ v) ≤ 1 / 2
  · exact ⟨integerQ v, integerQ_isHurwitz v, hint⟩
  · exact ⟨halfQ w, halfQ_isHurwitz w, by linarith⟩

/-- Euclidean division with a right quotient in the actual Hurwitz order,
including the quantitative half-norm bound and its strict consequence. -/
theorem hurwitz_right_division {a b : Q} (ha : IsHurwitz a)
    (hb : IsHurwitz b) (hb0 : b ≠ 0) :
    ∃ q r : Q, IsHurwitz q ∧ IsHurwitz r ∧ a = b * q + r ∧
      Quaternion.normSq r ≤ Quaternion.normSq b / 2 ∧
      Quaternion.normSq b / 2 < Quaternion.normSq b := by
  obtain ⟨q, hq, hnear⟩ := exists_hurwitz_near (b⁻¹ * a)
  refine ⟨q, a - b * q, hq, isHurwitz_sub ha (isHurwitz_mul hb hq), ?_, ?_, ?_⟩
  · noncomm_ring
  · have hr : a - b * q = b * (b⁻¹ * a - q) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    rw [hr, map_mul]
    have h := mul_le_mul_of_nonneg_left hnear (Quaternion.normSq_nonneg (a := b))
    linarith
  · have hpos : 0 < Quaternion.normSq b :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hb0))
    linarith

end DesertOctavian.V172
