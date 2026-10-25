import Mathlib

/-!
Connection brick: the sharp-cutoff mirror mode's spectral density.
`∫ w in (-(L/2))..(L/2), cosh(w/2) cos(τ w)` in closed form.
Pattern from RiemannHypothesis/BalanceLimit.lean `gaussian_pair_norm_sq`.
-/

namespace RiemannHypothesis.MirrorDensity

open Real intervalIntegral MeasureTheory

/-- Antiderivative-based closed form of the sharp mirror cosine transform. -/
theorem sharpMirror_cosTransform (τ L : ℝ) :
    (∫ w in (-(L / 2))..(L / 2), Real.cosh (w / 2) * Real.cos (τ * w)) =
      (2 / (1 / 4 + τ ^ 2)) *
        ((1 / 2) * Real.sinh (L / 4) * Real.cos (τ * L / 2)
          + τ * Real.cosh (L / 4) * Real.sin (τ * L / 2)) := by
  -- the antiderivative (up to the 1/(1/4+τ²) scaling)
  set G : ℝ → ℝ := fun w =>
    (1 / 2) * (Real.sinh (w / 2) * Real.cos (τ * w))
      + τ * (Real.cosh (w / 2) * Real.sin (τ * w)) with hG_def
  have hne : (1 / 4 + τ ^ 2) ≠ 0 := by positivity
  -- derivative of G
  have hG : ∀ x : ℝ,
      HasDerivAt G ((1 / 4 + τ ^ 2) * (Real.cosh (x / 2) * Real.cos (τ * x))) x := by
    intro x
    have hsinh : HasDerivAt (fun w : ℝ => Real.sinh (w / 2)) (Real.cosh (x / 2) * (1 / 2)) x := by
      have := (Real.hasDerivAt_sinh (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
      simpa using this
    have hcosh : HasDerivAt (fun w : ℝ => Real.cosh (w / 2)) (Real.sinh (x / 2) * (1 / 2)) x := by
      have := (Real.hasDerivAt_cosh (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
      simpa using this
    have hcos : HasDerivAt (fun w : ℝ => Real.cos (τ * w)) (-Real.sin (τ * x) * τ) x := by
      have := (Real.hasDerivAt_cos (τ * x)).comp x ((hasDerivAt_id x).const_mul τ)
      simpa using this
    have hsin : HasDerivAt (fun w : ℝ => Real.sin (τ * w)) (Real.cos (τ * x) * τ) x := by
      have := (Real.hasDerivAt_sin (τ * x)).comp x ((hasDerivAt_id x).const_mul τ)
      simpa using this
    have hG' := ((hsinh.mul hcos).const_mul (1 / 2)).add ((hcosh.mul hsin).const_mul τ)
    convert hG' using 1
    ring
  -- interval integrability of the scaled integrand
  have hint : IntervalIntegrable
      (fun w : ℝ => (1 / 4 + τ ^ 2) * (Real.cosh (w / 2) * Real.cos (τ * w)))
      volume (-(L / 2)) (L / 2) := by
    apply Continuous.intervalIntegrable
    fun_prop
  -- FTC
  have key : (∫ w in (-(L / 2))..(L / 2),
      (1 / 4 + τ ^ 2) * (Real.cosh (w / 2) * Real.cos (τ * w))) = G (L / 2) - G (-(L / 2)) :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hG x) hint
  rw [intervalIntegral.integral_const_mul] at key
  -- solve for the bare integral
  have key2 : (∫ w in (-(L / 2))..(L / 2), Real.cosh (w / 2) * Real.cos (τ * w)) =
      (G (L / 2) - G (-(L / 2))) / (1 / 4 + τ ^ 2) := by
    rw [eq_div_iff hne, mul_comm]; exact key
  rw [key2, hG_def]
  simp only
  -- normalize transcendental arguments
  have e1 : L / 2 / 2 = L / 4 := by ring
  have e2 : τ * (L / 2) = τ * L / 2 := by ring
  have e3 : -(L / 2) / 2 = -(L / 4) := by ring
  have e4 : τ * -(L / 2) = -(τ * L / 2) := by ring
  rw [e1, e2, e3, e4, Real.sinh_neg, Real.cosh_neg, Real.cos_neg, Real.sin_neg]
  field_simp
  ring

/-- The density squared with the denominator cleared (analogue of
`gaussian_pair_norm_sq`): the closed form the payment margin consumes. -/
theorem sharpMirror_density_sq (τ L : ℝ) :
    (∫ w in (-(L / 2))..(L / 2), Real.cosh (w / 2) * Real.cos (τ * w)) ^ 2
        * (1 / 4 + τ ^ 2) ^ 2 =
      4 * ((1 / 2) * Real.sinh (L / 4) * Real.cos (τ * L / 2)
          + τ * Real.cosh (L / 4) * Real.sin (τ * L / 2)) ^ 2 := by
  rw [sharpMirror_cosTransform]
  have hne : (1 / 4 + τ ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-! ## The sharp autocorrelation (landed 2026-07-05) -/

open Real intervalIntegral MeasureTheory

/-- The sharp mirror's autocorrelation in closed form (design-independent).
The identity holds for all `u, L` — the antiderivative `hG` is valid at every point
and the FTC needs no ordering of the endpoints, so no positivity/range hypotheses on
`u` are required. -/
theorem sharpMirror_autocorr (L u : ℝ) :
    (∫ w in (-(L / 2))..(L / 2 - u), Real.cosh (w / 2) * Real.cosh ((w + u) / 2))
      = Real.sinh ((L - u) / 2) + ((L - u) / 2) * Real.cosh (u / 2) := by
  -- product-to-sum: cosh(w/2)·cosh((w+u)/2) = (cosh(w+u/2) + cosh(u/2))/2
  have prod : ∀ x : ℝ,
      Real.cosh (x / 2) * Real.cosh ((x + u) / 2)
        = (Real.cosh (x + u / 2) + Real.cosh (u / 2)) / 2 := by
    intro x
    have h1 := Real.cosh_add (x / 2) ((x + u) / 2)
    have h2 := Real.cosh_sub (x / 2) ((x + u) / 2)
    have a1 : x / 2 + (x + u) / 2 = x + u / 2 := by ring
    have a2 : x / 2 - (x + u) / 2 = -(u / 2) := by ring
    rw [a1] at h1
    rw [a2, Real.cosh_neg] at h2
    rw [h1, h2]; ring
  -- antiderivative G(w) = (sinh(w+u/2) + w·cosh(u/2))/2 ; G' = integrand
  have hG : ∀ x : ℝ,
      HasDerivAt (fun w : ℝ => (Real.sinh (w + u / 2) + w * Real.cosh (u / 2)) / 2)
        (Real.cosh (x / 2) * Real.cosh ((x + u) / 2)) x := by
    intro x
    have hsinh : HasDerivAt (fun w : ℝ => Real.sinh (w + u / 2)) (Real.cosh (x + u / 2)) x := by
      have := (Real.hasDerivAt_sinh (x + u / 2)).comp x ((hasDerivAt_id x).add_const (u / 2))
      simpa using this
    have hlin : HasDerivAt (fun w : ℝ => w * Real.cosh (u / 2)) (Real.cosh (u / 2)) x := by
      have := (hasDerivAt_id x).mul_const (Real.cosh (u / 2))
      simpa using this
    have hG' := (hsinh.add hlin).div_const 2
    have hval : Real.cosh (x / 2) * Real.cosh ((x + u) / 2)
        = (Real.cosh (x + u / 2) + Real.cosh (u / 2)) / 2 := prod x
    rw [hval]
    exact hG'
  -- integrability of the integrand
  have hint : IntervalIntegrable
      (fun w : ℝ => Real.cosh (w / 2) * Real.cosh ((w + u) / 2))
      volume (-(L / 2)) (L / 2 - u) := by
    apply Continuous.intervalIntegrable
    fun_prop
  -- FTC
  have key := integral_eq_sub_of_hasDerivAt (fun x _ => hG x) hint
  rw [key]
  rw [show L / 2 - u + u / 2 = (L - u) / 2 from by ring,
      show -(L / 2) + u / 2 = -((L - u) / 2) from by ring, Real.sinh_neg]
  ring

end RiemannHypothesis.MirrorDensity
