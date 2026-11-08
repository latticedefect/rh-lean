import FeatureDefs

/-! Fibers of the actual four weighted blocks and cross-plane coordinate products.
The argument includes every zero coordinate and every number of active planes. -/
namespace DesertOctavian.V209
noncomputable section

theorem blockNorm_zero_iff (r : Fin 4) (x : VecR) :
    blockNorm r x = 0 ↔ ∀ i, plane i = r → x i = 0 := by
  fin_cases r
  · change x 0 ^ 2 + 6 * x 7 ^ 2 = 0 ↔ _
    constructor
    · intro h
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 7)]
      have h7 : x 7 = 0 := by nlinarith [sq_nonneg (x 0)]
      intro i hi
      fin_cases i <;> norm_num [plane] at hi ⊢ <;> assumption
    · intro h
      rw [h 0 (by decide), h 7 (by decide)]
      norm_num
  · change 2 * x 1 ^ 2 + 2 * x 5 ^ 2 = 0 ↔ _
    constructor
    · intro h
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 5)]
      have h5 : x 5 = 0 := by nlinarith [sq_nonneg (x 1)]
      intro i hi
      fin_cases i <;> norm_num [plane] at hi ⊢ <;> assumption
    · intro h
      rw [h 1 (by decide), h 5 (by decide)]
      norm_num
  · change 3 * x 2 ^ 2 + x 4 ^ 2 = 0 ↔ _
    constructor
    · intro h
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 4)]
      have h4 : x 4 = 0 := by nlinarith [sq_nonneg (x 2)]
      intro i hi
      fin_cases i <;> norm_num [plane] at hi ⊢ <;> assumption
    · intro h
      rw [h 2 (by decide), h 4 (by decide)]
      norm_num
  · change 6 * x 3 ^ 2 + 3 * x 6 ^ 2 = 0 ↔ _
    constructor
    · intro h
      have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 6)]
      have h6 : x 6 = 0 := by nlinarith [sq_nonneg (x 3)]
      intro i hi
      fin_cases i <;> norm_num [plane] at hi ⊢ <;> assumption
    · intro h
      rw [h 3 (by decide), h 6 (by decide)]
      norm_num

theorem blockNorm_scale_on (r : Fin 4) (x y : VecR) (c : ℝ)
    (h : ∀ i, plane i = r → y i = c * x i) :
    blockNorm r y = c ^ 2 * blockNorm r x := by
  fin_cases r
  · change y 0 ^ 2 + 6 * y 7 ^ 2 = c ^ 2 * (x 0 ^ 2 + 6 * x 7 ^ 2)
    rw [h 0 (by decide), h 7 (by decide)]
    ring
  · change 2 * y 1 ^ 2 + 2 * y 5 ^ 2 = c ^ 2 * (2 * x 1 ^ 2 + 2 * x 5 ^ 2)
    rw [h 1 (by decide), h 5 (by decide)]
    ring
  · change 3 * y 2 ^ 2 + y 4 ^ 2 = c ^ 2 * (3 * x 2 ^ 2 + x 4 ^ 2)
    rw [h 2 (by decide), h 4 (by decide)]
    ring
  · change 6 * y 3 ^ 2 + 3 * y 6 ^ 2 = c ^ 2 * (6 * x 3 ^ 2 + 3 * x 6 ^ 2)
    rw [h 3 (by decide), h 6 (by decide)]
    ring

theorem featureTransport_inPlane (x y : VecR) (a b : ℝ) (ha : a ≠ 0)
    (h : featureTransport x y a b) (r : Fin 4) (hx : inPlane r x) :
    inPlane r y := by
  intro i hi
  have hz : blockNorm (plane i) x = 0 := (blockNorm_zero_iff _ _).mpr (by
    intro j hj
    apply hx j
    rwa [hj])
  have hy : blockNorm (plane i) y = 0 := by
    have he := h.2 (plane i)
    rw [hz, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left ha
  exact (blockNorm_zero_iff _ _).mp hy i rfl

theorem feature_fiber (x y : VecR) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < normSq x) (h : featureTransport x y a b) :
    (∃ c : ℝ, c ≠ 0 ∧ y = c • x ∧ a * c ^ 2 = b) ∨ samePlane x y := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hxi : ∃ i, x i ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hx0 : x = 0 := funext hn
    have he : normSq x = 0 := (normSq_eq_zero_iff x).mpr hx0
    linarith
  obtain ⟨i, hi⟩ := hxi
  by_cases hp : inPlane (plane i) x
  · exact Or.inr ⟨plane i, hp, featureTransport_inPlane x y a b ha0 h _ hp⟩
  · have hjex : ∃ j, plane j ≠ plane i ∧ x j ≠ 0 := by
      simpa only [inPlane, not_forall, not_imp] using hp
    obtain ⟨j, hji, hj⟩ := hjex
    have hij := h.1 i j (Ne.symm hji)
    have hprod : b * x i * x j ≠ 0 := mul_ne_zero (mul_ne_zero hb0 hi) hj
    have hyi : y i ≠ 0 := by
      intro he
      rw [he, mul_zero, zero_mul] at hij
      exact hprod hij.symm
    let c : ℝ := b * x i / (a * y i)
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hb0 hi) (mul_ne_zero ha0 hyi)
    have hout : ∀ k, plane k ≠ plane i → y k = c * x k := by
      intro k hk
      have he := h.1 i k (Ne.symm hk)
      dsimp [c]
      apply (mul_left_cancel₀ (mul_ne_zero ha0 hyi))
      calc
        a * y i * y k = b * x i * x k := he
        _ = a * y i * (b * x i / (a * y i) * x k) := by
          field_simp
    have hbj : blockNorm (plane j) x ≠ 0 := by
      intro he
      exact hj ((blockNorm_zero_iff _ _).mp he j rfl)
    have hscale : blockNorm (plane j) y = c ^ 2 * blockNorm (plane j) x :=
      blockNorm_scale_on _ x y c (by
        intro k hk
        exact hout k (by rwa [hk]))
    have hnorm : a * c ^ 2 = b := by
      apply mul_right_cancel₀ hbj
      calc
        a * c ^ 2 * blockNorm (plane j) x = a * blockNorm (plane j) y := by
          rw [hscale]
          ring
        _ = b * blockNorm (plane j) x := h.2 _
    have hall : ∀ k, y k = c * x k := by
      intro k
      by_cases hk : plane k = plane i
      · have he := h.1 j k (by rwa [hk])
        rw [hout j hji, ← hnorm] at he
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha0 hc) hj)
        calc
          (a * c * x j) * y k = a * (c * x j) * y k := by ring
          _ = (a * c ^ 2) * x j * x k := he
          _ = (a * c * x j) * (c * x k) := by ring
      · exact hout k hk
    exact Or.inl ⟨c, hc, funext hall, hnorm⟩

end
end DesertOctavian.V209
