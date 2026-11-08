import Mathlib

/-!
# The drift law of vanishing integrals (V68d)

A self-crossing of half-width `d` centred at `s = σ + im` is a zero of the window integral `windowZeta d s`
(`LoopPoints.lean`). Follow a curve of such crossings, `windowZeta d (c d) = 0`. Its motion is fixed by the two velocities
of the trail at the crossing, `ζ₊ = ζ(c + id)` (second passage) and `ζ₋ = ζ(c - id)` (first passage):

* `windowZero_drift`: `(ζ₊ - ζ₋) c' = -i (ζ₊ + ζ₋)`.
* `windowZero_drift_re`: `Re c' · |ζ₊ - ζ₋|² = 2 Im (ζ₋ · conj ζ₊)`. The crossing moves right (to larger `σ`) as the
  window grows iff the second passage crosses the first clockwise.
* **`critical_crossing_drift`**: for a crossing on the critical line, with `t₁ = m - d`, `t₂ = m + d`,
  `Re c' · |ζ₊ - ζ₋|² = 2 Z(t₁) Z(t₂) sin (θ(t₂) - θ(t₁))`. Its sideways motion is fixed by the lens phase across the
  window and the signs of Hardy's `Z` at its two ends.

The window is required to stay off the real axis (`d < |Im c|`), so a ball around `c` avoiding the pole holds a primitive
of ζ.
-/

open Complex Real Set Filter Topology Metric ComplexConjugate

namespace Generations

/-- **Drift law.** Along a differentiable curve of zeros of the window integral, `(ζ₊ - ζ₋) c' = -i (ζ₊ + ζ₋)`. -/
theorem windowZero_drift {c : ℝ → ℂ} {c' : ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hc : HasDerivAt c c' d₀)
    (him : d₀ < |(c d₀).im|) (hzero : ∀ᶠ d in 𝓝 d₀, windowZeta d (c d) = 0) :
    (riemannZeta (c d₀ + d₀ * I) - riemannZeta (c d₀ - d₀ * I)) * c' =
      -I * (riemannZeta (c d₀ + d₀ * I) + riemannZeta (c d₀ - d₀ * I)) := by
  set s₀ := c d₀ with hs₀
  set R := (d₀ + |s₀.im|) / 2 with hR
  have hRd : d₀ < R := by rw [hR]; linarith
  have hRm : R < |s₀.im| := by rw [hR]; linarith
  -- the ball of radius `R` about `s₀` avoids the pole
  have hball1 : ∀ z ∈ ball s₀ R, z ≠ 1 := by
    intro z hz h
    rw [h, mem_ball, dist_eq_norm] at hz
    have e := Complex.abs_im_le_norm (1 - s₀)
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at e
    linarith
  have hζ : DifferentiableOn ℂ riemannZeta (ball s₀ R) := fun z hz =>
    (differentiableAt_riemannZeta (hball1 z hz)).differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := hζ.isExactOn_ball
  -- near `d₀` the window integral is `-i (Φ(c + id) - Φ(c - id))`
  have hcont : ContinuousAt (fun d => ‖c d - s₀‖ + d) d₀ :=
    ((hc.continuousAt.sub continuousAt_const).norm).add continuousAt_id
  have hnear : ∀ᶠ d in 𝓝 d₀, ‖c d - s₀‖ + d < R ∧ 0 < d := by
    have h1 : ∀ᶠ d in 𝓝 d₀, ‖c d - s₀‖ + d < R := by
      have : ‖c d₀ - s₀‖ + d₀ < R := by rw [← hs₀, sub_self, norm_zero, zero_add]; exact hRd
      exact hcont.eventually (gt_mem_nhds this)
    exact h1.and (lt_mem_nhds hd₀)
  have hF0 : (fun d : ℝ => -I * (Φ (c d + d * I) - Φ (c d - d * I))) =ᶠ[𝓝 d₀] fun _ => (0 : ℂ) := by
    filter_upwards [hnear, hzero] with d hd hw
    rw [← windowZeta_primitive hball1 hΦ hd.2.le hd.1, hw]
  -- the derivative of that expression
  have hdI : ‖(d₀ : ℂ) * I‖ = d₀ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hd₀.le]
  have hp : s₀ + d₀ * I ∈ ball s₀ R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hdI]; exact hRd
  have hm : s₀ - d₀ * I ∈ ball s₀ R := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hdI]; exact hRd
  have hI : HasDerivAt (fun d : ℝ => (d : ℂ) * I) I d₀ := by
    simpa using (hasDerivAt_id d₀).ofReal_comp.mul_const I
  have hplus : HasDerivAt (fun d : ℝ => Φ (c d + d * I)) (riemannZeta (s₀ + d₀ * I) * (c' + I)) d₀ :=
    (hΦ _ hp).comp d₀ (hc.add hI)
  have hminus : HasDerivAt (fun d : ℝ => Φ (c d - d * I)) (riemannZeta (s₀ - d₀ * I) * (c' - I)) d₀ :=
    (hΦ _ hm).comp d₀ (hc.sub hI)
  have hF := (hplus.sub hminus).const_mul (-I)
  have hF' : HasDerivAt (fun d : ℝ => -I * (Φ (c d + d * I) - Φ (c d - d * I))) 0 d₀ :=
    (hasDerivAt_const d₀ (0 : ℂ)).congr_of_eventuallyEq hF0
  have h := hF.unique hF'
  linear_combination I * h +
    ((riemannZeta (s₀ + d₀ * I) - riemannZeta (s₀ - d₀ * I)) * c' +
      I * (riemannZeta (s₀ + d₀ * I) + riemannZeta (s₀ - d₀ * I))) * I_sq

/-- `Re (z) · |a - b|² = 2 Im (b · conj a)` when `z (a - b) = -i (a + b)`. -/
lemma drift_re_aux {a b z : ℂ} (h : (a - b) * z = -I * (a + b)) :
    z.re * ‖a - b‖ ^ 2 = 2 * (b * conj a).im := by
  have hn : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = (a - b) * conj (a - b) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : z * ((‖a - b‖ ^ 2 : ℝ) : ℂ) = -I * (a + b) * conj (a - b) := by
    rw [hn, ← h]; ring
  have hre := congrArg Complex.re key
  rw [Complex.re_mul_ofReal] at hre
  rw [hre]
  simp only [map_sub, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Sideways drift.** `Re c' · |ζ₊ - ζ₋|² = 2 Im (ζ₋ · conj ζ₊)`: the crossing moves to larger `σ` as the window grows
iff `Im (ζ₋ conj ζ₊) > 0`, i.e. iff the second passage turns clockwise from the first. -/
theorem windowZero_drift_re {c : ℝ → ℂ} {c' : ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hc : HasDerivAt c c' d₀)
    (him : d₀ < |(c d₀).im|) (hzero : ∀ᶠ d in 𝓝 d₀, windowZeta d (c d) = 0) :
    c'.re * ‖riemannZeta (c d₀ + d₀ * I) - riemannZeta (c d₀ - d₀ * I)‖ ^ 2 =
      2 * (riemannZeta (c d₀ - d₀ * I) * conj (riemannZeta (c d₀ + d₀ * I))).im :=
  drift_re_aux (windowZero_drift hd₀ hc him hzero)

/-- **Drift of a crossing on the critical line.** For a crossing centred at `1/2 + im` with half-width `d`
(`t₁ = m - d`, `t₂ = m + d`): `Re c' · |ζ₊ - ζ₋|² = 2 Z(t₁) Z(t₂) sin (θ(t₂) - θ(t₁))`. -/
theorem critical_crossing_drift {c : ℝ → ℂ} {c' : ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hc : HasDerivAt c c' d₀)
    (him : d₀ < |(c d₀).im|) (hzero : ∀ᶠ d in 𝓝 d₀, windowZeta d (c d) = 0) (hline : (c d₀).re = 1 / 2) :
    c'.re * ‖riemannZeta (c d₀ + d₀ * I) - riemannZeta (c d₀ - d₀ * I)‖ ^ 2 =
      2 * (hardyZ ((c d₀).im - d₀) * hardyZ ((c d₀).im + d₀) *
        Real.sin (rsTheta ((c d₀).im + d₀) - rsTheta ((c d₀).im - d₀))) := by
  rw [windowZero_drift_re hd₀ hc him hzero]
  set m := (c d₀).im
  have ep : c d₀ + d₀ * I = 1 / 2 + ((m + d₀ : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [hline, m]
  have em : c d₀ - d₀ * I = 1 / 2 + ((m - d₀ : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [hline, m]
  rw [ep, em, zeta_crit_eq, zeta_crit_eq, heading_eq_exp, heading_eq_exp]
  have key : Complex.exp (-(rsTheta (m - d₀) : ℂ) * I) * (hardyZ (m - d₀) : ℂ) *
      conj (Complex.exp (-(rsTheta (m + d₀) : ℂ) * I) * (hardyZ (m + d₀) : ℂ)) =
      ((hardyZ (m - d₀) * hardyZ (m + d₀) : ℝ) : ℂ) *
        Complex.exp (((rsTheta (m + d₀) - rsTheta (m - d₀) : ℝ) : ℂ) * I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hc : conj (-(rsTheta (m + d₀) : ℂ) * I) = (rsTheta (m + d₀) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hc]
    have e2 : ((rsTheta (m + d₀) - rsTheta (m - d₀) : ℝ) : ℂ) * I =
        -(rsTheta (m - d₀) : ℂ) * I + (rsTheta (m + d₀) : ℂ) * I := by push_cast; ring
    rw [e2, Complex.exp_add]
    push_cast
    ring
  rw [key, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

end Generations
