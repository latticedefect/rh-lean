import RiemannHypothesis.TheSwing
import RiemannHypothesis.PairGramExpansion
import Mathlib.NumberTheory.LSeries.Nonvanishing

open RiemannHypothesis

/-- The thesis's RH gives our leaf exactly (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
theorem leaf_of_thesisRH (h : RiemannHypothesis.RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

/-- Elementary: a quadratic `a + 2bt + ct²` with `a, c ≥ 0` and `b² ≤ ac` is nonnegative. -/
theorem quad_nonneg_of_cs {a b c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) :
    0 ≤ c * t ^ 2 + 2 * b * t + a := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    have hb0 : b = 0 := by
      have : b ^ 2 ≤ 0 := by simpa using hb
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg b))
    simp [hb0, ha]
  · have key : 0 ≤ c * (c * t ^ 2 + 2 * b * t + a) := by
      nlinarith [sq_nonneg (c * t + b)]
    exact nonneg_of_mul_nonneg_right key hpos

/-- **Photon-free positivity plus the Cauchy–Schwarz payment along one photon window gives Stability.**
Here `weilForm x g = weilFormBilinear x g g` and the cross term in the pencil expansion is
`2 · weilFormBilinear`, exactly as the thesis's `weilForm_pencil` states it. -/
theorem stability_of_photonFree_and_payment
    (e : ℝ → ℝ → ℝ)
    (he : ∀ x, 1 < x → IsWindow x (e x)) (he1 : ∀ x, 1 < x → poleMoment (e x) = 1)
    (hfree : ∀ x, 1 < x → ∀ h, IsWindow x h → poleMoment h = 0 → 0 ≤ weilForm x h)
    (hpay : ∀ x, 1 < x → ∀ h, IsWindow x h → poleMoment h = 0 →
      (PairGram.weilFormBilinear x h (e x)) ^ 2 ≤ weilForm x h * weilForm x (e x))
    (hepos : ∀ x, 1 < x → 0 ≤ weilForm x (e x)) :
    StabilityHypothesis := by
  intro x hx g hg
  set t := poleMoment g with ht
  set h : ℝ → ℝ := fun w => g w + (-t) * e x w with hh
  have hhw : IsWindow x h := PairGramExpansion.isWindow_pencil hg (he x hx) (-t)
  have hh0 : poleMoment h = 0 := by
    rw [hh, PairGramExpansion.poleMoment_pencil hg (he x hx) (-t), he1 x hx]; ring
  have hgeq : g = fun w => h w + t * e x w := by
    funext w; simp only [hh]; ring
  have hexp := PairGramExpansion.weilForm_pencil x hx hhw (he x hx) t
  have : weilForm x g = weilForm x (fun w => h w + t * e x w) := by rw [← hgeq]
  rw [this, hexp]
  exact quad_nonneg_of_cs (hfree x hx h hhw hh0) (hepos x hx) (hpay x hx h hhw hh0)

theorem zeta_ne_zero_of_photonFree_and_payment
    (e : ℝ → ℝ → ℝ)
    (he : ∀ x, 1 < x → IsWindow x (e x)) (he1 : ∀ x, 1 < x → poleMoment (e x) = 1)
    (hfree : ∀ x, 1 < x → ∀ h, IsWindow x h → poleMoment h = 0 → 0 ≤ weilForm x h)
    (hpay : ∀ x, 1 < x → ∀ h, IsWindow x h → poleMoment h = 0 →
      (PairGram.weilFormBilinear x h (e x)) ^ 2 ≤ weilForm x h * weilForm x (e x))
    (hepos : ∀ x, 1 < x → 0 ≤ weilForm x (e x)) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH (TheSwing.stability_iff_rh.mp
    (stability_of_photonFree_and_payment e he he1 hfree hpay hepos))

#print axioms leaf_of_thesisRH
#print axioms stability_of_photonFree_and_payment
#print axioms zeta_ne_zero_of_photonFree_and_payment
