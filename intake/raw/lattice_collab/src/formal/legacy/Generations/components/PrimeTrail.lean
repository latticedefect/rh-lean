import Mathlib

/-!
# The prime-built trail (V55c)

At depth `X` the trail is driven by the truncated Euler product instead of `ζ`:
`primeVelocity X c t = (∏_{p ≤ X} (1 - p^{-s})⁻¹) · exp(c t)`, `s = 1/2 + it`, where `exp(c t)` is any density/boundary
correction (V55 uses `c = -ℓ_X(s) + E₁((s-1) log 2)`, `ℓ_X = ∫₂^X x^{-s} dx / log x`).

* `primeVelocity_ne_zero`: at every finite depth the prime-built trail never stops.
* `hasDerivAt_primeTrail`: the prime-built trail `∫₀ᵗ primeVelocity` has that velocity.
* `continuous_primeTangent`: its unit tangent is continuous, so it has no cusps at any finite depth.
  Contrast `trail_cusp_left/right` (Trail.lean): the ζ trail's unit tangent flips at every sign change of `Z`.
  Touchdowns (cusps) exist only in the limit `X → ∞`.
-/

open Complex Filter Topology

namespace Generations

lemma one_sub_natCast_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re := Complex.norm_natCast_cpow_of_pos hp.pos _
  rw [h1, norm_one, Complex.neg_re] at hn
  have hlt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  linarith

lemma continuous_eulerHalf_crit (X : ℕ) : Continuous (fun t : ℝ => eulerHalf X (1 / 2 + t * I)) := by
  unfold eulerHalf
  apply continuous_finset_prod
  intro p hp
  have hpp := (Finset.mem_filter.mp hp).2
  have hpow : Continuous (fun t : ℝ => (p : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hpp.ne_zero))
  exact (continuous_const.sub hpow).inv₀ (fun t => one_sub_natCast_cpow_ne_zero hpp (by simp))

/-- The prime-built trail's velocity at depth `X`, with correction `exp (c t)`. -/
noncomputable def primeVelocity (X : ℕ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  eulerHalf X (1 / 2 + t * I) * exp (c t)

/-- **At every finite depth the prime-built trail never stops.** -/
theorem primeVelocity_ne_zero (X : ℕ) (c : ℝ → ℂ) (t : ℝ) : primeVelocity X c t ≠ 0 :=
  mul_ne_zero (eulerHalf_ne_zero X (by simp)) (exp_ne_zero _)

lemma continuous_primeVelocity (X : ℕ) {c : ℝ → ℂ} (hc : Continuous c) :
    Continuous (primeVelocity X c) :=
  (continuous_eulerHalf_crit X).mul (Complex.continuous_exp.comp hc)

/-- The prime-built trail at depth `X`. -/
noncomputable def primeTrail (X : ℕ) (c : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u in (0 : ℝ)..t, primeVelocity X c u

theorem hasDerivAt_primeTrail (X : ℕ) {c : ℝ → ℂ} (hc : Continuous c) (t : ℝ) :
    HasDerivAt (primeTrail X c) (primeVelocity X c t) t :=
  ((continuous_primeVelocity X hc).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- **No cusps at finite depth:** the prime-built trail's unit tangent is continuous. -/
theorem continuous_primeTangent (X : ℕ) {c : ℝ → ℂ} (hc : Continuous c) :
    Continuous (fun t => primeVelocity X c t / (‖primeVelocity X c t‖ : ℂ)) := by
  have hV := continuous_primeVelocity X hc
  exact hV.div (Complex.continuous_ofReal.comp hV.norm)
    (fun t => by exact_mod_cast norm_ne_zero_iff.mpr (primeVelocity_ne_zero X c t))

end Generations
