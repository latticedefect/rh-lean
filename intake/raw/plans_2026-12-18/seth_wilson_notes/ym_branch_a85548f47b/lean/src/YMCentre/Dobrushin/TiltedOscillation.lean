import YMCentre.Dobrushin.TiltedCovariance

/-!
# Oscillation bound for an exponential tilt (`YMCentre/Dobrushin/TiltedOscillation.lean`)

[AUTHOR: Claude (CLAUDE-T13-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T13-A (ii), draft in `scratch/claude/t13/`. Generic measure theory; no physics objects.

Setting: a finite measure `μ ≠ 0`; measurable `h0, dh, f : Ω → ℝ` with `h0 ≤ C0`,
`mh ≤ dh ≤ Mh`, `mf ≤ f ≤ Mf`. The tilted expectation is
`tiltE μ h0 dh f t = (∫ f e^{h0 + t dh} dμ) / (∫ e^{h0 + t dh} dμ)`.
* `hasDerivAt_tilt`: `d/dt ∫ g e^{h0 + t dh} = ∫ g dh e^{h0 + t dh}` (dominated differentiation,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, bound `Cg Cd e^{C0 + (|t|+1) Cd}` on
  `ball t 1`).
* `tiltE′(t) = Cov_t(f, dh)`, bounded by `weighted_gruss` (`TiltedCovariance`).
* **`tilted_oscillation`**: `|tiltE … 1 − tiltE … 0| ≤ (1/4)(Mh − mh)(Mf − mf)`, by
  `exists_hasDerivAt_eq_slope` on `[0, 1]`.
Only an upper bound on `h0` is assumed (integrability); no lower bound, no continuity.

**Scope note (not formalised)** (corrected per Codex review T13-C1,
coordination/reviews/CODEX_REF_CLAUDE_T13_A.md). Taking `osc f ≤ 1` bounds the
total-variation distance between the two tilted measures by `osc(dh)/4`. In 4D SU(2) Wilson
theory (`wilsonAction`, `Statements.lean`) each plaquette contributes `β(1 − u_p)` with
`u_p = ½ Re Tr U_p ∈ [−1, 1]` for `N = 2`. Changing one neighbour link that shares exactly one
plaquette `p` with the variable link changes the single-link log-density by
`dh = β(u_p′ − u_p)`, so `|dh| ≤ 2|β|` and `osc(dh) ≤ 4|β|`. This is sharp: with every other
link `I`, the neighbour `B = U(0,1)` of `V = U(0,0)` taken at `B = I` versus `B = −I` gives
`dh = −2β u(V)`, and `u(V) = ±1` at `V = ±I`. So each neighbour contributes total variation at
most `osc(dh)/4 ≤ |β|`. For `L ≥ 3` a link shares a plaquette with 18 distinct other links, so
the Dobrushin row sum is at most `18|β|`, and `|β| < 1/18` is sufficient for it to be `< 1`.
At `L = 2` parallel neighbours coincide, so multiplicities must be counted explicitly. That is a
**strong-coupling** statement only: 4D U(1) is also gapped at strong coupling, so it is
K1-consistent but proves no weak-coupling gap. The 18-neighbour count and the Dobrushin
uniqueness theorem are not formalised here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Dobrushin

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Tilted partition function `∫ e^{h0 + t dh} dμ`. -/
def tiltZ (μ : Measure Ω) (h0 dh : Ω → ℝ) (t : ℝ) : ℝ := ∫ x, Real.exp (h0 x + t * dh x) ∂μ

/-- Tilted numerator `∫ f e^{h0 + t dh} dμ`. -/
def tiltN (μ : Measure Ω) (h0 dh f : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ x, f x * Real.exp (h0 x + t * dh x) ∂μ

/-- Tilted expectation `E(t) = tiltN / tiltZ`. -/
def tiltE (μ : Measure Ω) (h0 dh f : Ω → ℝ) (t : ℝ) : ℝ := tiltN μ h0 dh f t / tiltZ μ h0 dh t

omit [MeasurableSpace Ω] in
theorem exp_tilt_le {h0 dh : Ω → ℝ} {C0 Cd : ℝ} (hC0 : ∀ x, h0 x ≤ C0)
    (hCd : ∀ x, |dh x| ≤ Cd) {s r : ℝ} (hs : |s| ≤ r) (x : Ω) :
    Real.exp (h0 x + s * dh x) ≤ Real.exp (C0 + r * Cd) := by
  apply Real.exp_le_exp.mpr
  have h1 : s * dh x ≤ |s| * |dh x| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |s| * |dh x| ≤ r * Cd := mul_le_mul hs (hCd x) (abs_nonneg _) ((abs_nonneg _).trans hs)
  linarith [hC0 x]

theorem integrable_tilt [IsFiniteMeasure μ] {h0 dh g : Ω → ℝ} (hh0 : Measurable h0)
    (hdh : Measurable dh) (hg : Measurable g) {C0 Cd Cg : ℝ} (hC0 : ∀ x, h0 x ≤ C0)
    (hCd : ∀ x, |dh x| ≤ Cd) (hCg : ∀ x, |g x| ≤ Cg) (s : ℝ) :
    Integrable (fun x => g x * Real.exp (h0 x + s * dh x)) μ := by
  have hm : Measurable fun x => g x * Real.exp (h0 x + s * dh x) :=
    hg.mul (hh0.add (hdh.const_mul s)).exp
  refine (integrable_const (Cg * Real.exp (C0 + |s| * Cd))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  show ‖g x * Real.exp (h0 x + s * dh x)‖ ≤ Cg * Real.exp (C0 + |s| * Cd)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (hCg x) (exp_tilt_le hC0 hCd le_rfl x) (Real.exp_pos _).le
    ((abs_nonneg _).trans (hCg x))

/-- Differentiation under the integral sign. -/
theorem hasDerivAt_tilt [IsFiniteMeasure μ] {h0 dh g : Ω → ℝ} (hh0 : Measurable h0)
    (hdh : Measurable dh) (hg : Measurable g) {C0 Cd Cg : ℝ} (hC0 : ∀ x, h0 x ≤ C0)
    (hCd : ∀ x, |dh x| ≤ Cd) (hCg : ∀ x, |g x| ≤ Cg) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, g x * Real.exp (h0 x + s * dh x) ∂μ)
      (∫ x, g x * dh x * Real.exp (h0 x + t * dh x) ∂μ) t := by
  have hm : ∀ s : ℝ, Measurable fun x => g x * Real.exp (h0 x + s * dh x) :=
    fun s => hg.mul (hh0.add (hdh.const_mul s)).exp
  have hm' : Measurable fun x => g x * dh x * Real.exp (h0 x + t * dh x) :=
    (hg.mul hdh).mul (hh0.add (hdh.const_mul t)).exp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => g x * Real.exp (h0 x + s * dh x))
    (F' := fun s x => g x * dh x * Real.exp (h0 x + s * dh x))
    (bound := fun _ => Cg * Cd * Real.exp (C0 + (|t| + 1) * Cd))
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    (integrable_tilt hh0 hdh hg hC0 hCd hCg t) hm'.aestronglyMeasurable
    (ae_of_all _ fun x s hs => ?_) (integrable_const _) (ae_of_all _ fun x s _ => ?_)).2
  · have hst : |s| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s t
      linarith
    have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg x)
    have hCd0 : 0 ≤ Cd := (abs_nonneg _).trans (hCd x)
    show ‖g x * dh x * Real.exp (h0 x + s * dh x)‖ ≤ Cg * Cd * Real.exp (C0 + (|t| + 1) * Cd)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (hCg x) (hCd x) (abs_nonneg _) hCg0) (exp_tilt_le hC0 hCd hst x)
      (Real.exp_pos _).le (mul_nonneg hCg0 hCd0)
  · show HasDerivAt (fun s => g x * Real.exp (h0 x + s * dh x))
      (g x * dh x * Real.exp (h0 x + s * dh x)) s
    exact ((((hasDerivAt_id' (x := s)).mul_const (dh x)).const_add (h0 x)).exp.const_mul
      (g x)).congr_deriv (by ring)

/-- **Oscillation bound for an exponential tilt**:
`|E(1) − E(0)| ≤ (1/4)(Mh − mh)(Mf − mf)`. -/
theorem tilted_oscillation [IsFiniteMeasure μ] [NeZero μ] {h0 dh f : Ω → ℝ}
    (hh0 : Measurable h0) (hdh : Measurable dh) (hf : Measurable f) {C0 mh Mh mf Mf : ℝ}
    (hC0 : ∀ x, h0 x ≤ C0) (hdhb : ∀ x, mh ≤ dh x ∧ dh x ≤ Mh)
    (hfb : ∀ x, mf ≤ f x ∧ f x ≤ Mf) :
    |tiltE μ h0 dh f 1 - tiltE μ h0 dh f 0| ≤ (1 / 4) * (Mh - mh) * (Mf - mf) := by
  have hCd := abs_le_of_bounds hdhb
  have hCf := abs_le_of_bounds hfb
  have h1b : ∀ _ : Ω, |(1 : ℝ)| ≤ 1 := fun _ => by rw [abs_one]
  have hw : ∀ t : ℝ, Integrable (fun x => Real.exp (h0 x + t * dh x)) μ := fun t => by
    simpa only [one_mul] using
      integrable_tilt (μ := μ) (g := fun _ => (1 : ℝ)) hh0 hdh measurable_const hC0 hCd h1b t
  have hZpos : ∀ t, 0 < tiltZ μ h0 dh t := fun t => integral_exp_pos (hw t)
  have hZ : ∀ t, HasDerivAt (tiltZ μ h0 dh) (∫ x, dh x * Real.exp (h0 x + t * dh x) ∂μ) t :=
    fun t => by
      have h := hasDerivAt_tilt (μ := μ) (g := fun _ => (1 : ℝ)) hh0 hdh measurable_const hC0 hCd
        h1b t
      simp only [one_mul] at h
      exact h
  have hN : ∀ t, HasDerivAt (tiltN μ h0 dh f)
      (∫ x, f x * dh x * Real.exp (h0 x + t * dh x) ∂μ) t :=
    fun t => hasDerivAt_tilt hh0 hdh hf hC0 hCd hCf t
  let E' : ℝ → ℝ := fun t => ((∫ x, f x * dh x * Real.exp (h0 x + t * dh x) ∂μ) * tiltZ μ h0 dh t -
    tiltN μ h0 dh f t * (∫ x, dh x * Real.exp (h0 x + t * dh x) ∂μ)) / tiltZ μ h0 dh t ^ 2
  have hE : ∀ t, HasDerivAt (tiltE μ h0 dh f) (E' t) t := fun t =>
    (hN t).div (hZ t) (hZpos t).ne'
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (tiltE μ h0 dh f) E' zero_lt_one
    (fun t _ => (hE t).continuousAt.continuousWithinAt) (fun t _ => hE t)
  rw [sub_zero, div_one] at hc
  rw [← hc]
  have hG := weighted_gruss (μ := μ) (w := fun x => Real.exp (h0 x + c * dh x)) (hw c)
    (fun x => (Real.exp_pos _).le) (hZpos c) hf hdh hfb hdhb
  have hZ2 : 0 < tiltZ μ h0 dh c ^ 2 := pow_pos (hZpos c) 2
  show |((∫ x, f x * dh x * Real.exp (h0 x + c * dh x) ∂μ) * tiltZ μ h0 dh c -
    tiltN μ h0 dh f c * (∫ x, dh x * Real.exp (h0 x + c * dh x) ∂μ)) / tiltZ μ h0 dh c ^ 2| ≤ _
  rw [abs_div, abs_of_pos hZ2, div_le_iff₀ hZ2]
  unfold tiltZ tiltN
  beta_reduce at hG
  calc _ ≤ (1 / 4) * (Mf - mf) * (Mh - mh) * (∫ x, Real.exp (h0 x + c * dh x) ∂μ) ^ 2 := hG
    _ = _ := by ring

end YMCentre.Dobrushin
