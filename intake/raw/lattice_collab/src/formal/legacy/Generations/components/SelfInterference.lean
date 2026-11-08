import Mathlib

/-!
# The self-interference ratio of ζ's sieve, and the robust target

* `chiZ s = Γ_ℝ(1-s)/Γ_ℝ(s)`, the functional-equation factor: `ζ(s) = χ(s) ζ(1-s)` in the strip
  (`riemannZeta_eq_chiZ_mul`).
* `selfRatio X s = χ(s) E_X(1-s) / E_X(s)`: the single species interfering with its own mirror.
  - `selfRatio_ne_zero`, `differentiableOn_selfRatio`: analytic and never zero in `0 < Re s < 1`
    (single species: the input of the channel theorem; `log |R|` is harmonic there with no sources).
  - `selfRatio_on_line`: on the critical line `R_X(1/2+it) = exp(-2 i Φ_X(t))`, where `Φ_X` is
    `zetaSievePhase`; `selfRatio_eq_neg_one_iff`: teeth are exactly the points where `R_X = -1`.
* `unbalanced X λ s = E_X(s) + λ χ(s) E_X(1-s)`; `unbalanced_eq_zero_iff`: its zeros are exactly the
  points where `R_X = -1/λ` (the second omitted value of the Montel route).
* **The robust target.** `RatioBounded M Ξ`: on every window, for all late `X`, `|R_X| ≤ M` within
  `Ξ / log X` of the line. `ratioBounded_phasor_speed` (Cauchy estimate): then the sieve's unit phasor
  `t ↦ exp(-2 i Φ_X(t))` moves at speed at most `M log X / Ξ` — the phase speed is `O(log X)`.

**Superseded.** `RobustTarget` is *false* (`not_robustTarget`, `Compensated.lean`): in a fixed window,
as `X → ∞`, ζ's pole puts `Re[X^{1/2-it}/(1/2-it)]` (size `√X/|t|`) into the phase speed. The
pole-compensated ratio `compRatio` repairs this, and `riemannHypothesis_of_compTarget` proves
`CompTarget → RiemannHypothesis`.
-/

open Real Filter ComplexConjugate

namespace Generations

/-- The functional-equation factor. -/
noncomputable def chiZ (s : ℂ) : ℂ := Complex.Gammaℝ (1 - s) * (Complex.Gammaℝ s)⁻¹

theorem riemannZeta_eq_chiZ_mul {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = chiZ s * riemannZeta (1 - s) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hs1 : 1 - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hg : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have hg' : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero hs1, completedRiemannZeta_one_sub,
    chiZ]
  field_simp

/-- The self-interference ratio of the depth-`X` sieve. -/
noncomputable def selfRatio (X : ℕ) (s : ℂ) : ℂ := chiZ s * eulerHalf X (1 - s) / eulerHalf X s

lemma re_one_sub_pos {s : ℂ} (h1 : s.re < 1) : 0 < (1 - s).re := by simp; linarith

theorem selfRatio_ne_zero (X : ℕ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : selfRatio X s ≠ 0 := by
  unfold selfRatio chiZ
  have hg : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have hg' : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (re_one_sub_pos h1)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hg' (inv_ne_zero hg))
    (eulerHalf_ne_zero X (re_one_sub_pos h1))) (eulerHalf_ne_zero X h0)

/-- One Euler factor `1 - p^{-s}` is nonzero for `Re s > 0`. -/
lemma euler_factor_ne_zero' {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re := Complex.norm_natCast_cpow_of_pos hp.pos _
  rw [h1, norm_one, Complex.neg_re] at hn
  have hlt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  linarith

lemma differentiableAt_eulerHalf (X : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (eulerHalf X) s := by
  unfold eulerHalf
  refine DifferentiableAt.fun_finset_prod (fun p hp => ?_)
  have hpp := (Finset.mem_filter.mp hp).2
  have hd : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) s :=
    (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hpp.ne_zero))).const_sub 1
  exact hd.inv (euler_factor_ne_zero' hpp hs)

lemma differentiableAt_Gammaℝ {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gammaℝ z := by
  have h := (Complex.differentiable_Gammaℝ_inv z).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz))
  have e : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹)⁻¹ = Complex.Gammaℝ := by funext s; simp
  rw [e] at h; exact h

theorem differentiableOn_selfRatio (X : ℕ) :
    DifferentiableOn ℂ (selfRatio X) {s : ℂ | 0 < s.re ∧ s.re < 1} := by
  intro s ⟨h0, h1⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold selfRatio chiZ
  have hG1 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gammaℝ (1 - s)) s :=
    (differentiableAt_Gammaℝ (re_one_sub_pos h1)).comp s (differentiableAt_id.const_sub 1)
  have hG2 : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv s
  have hE1 : DifferentiableAt ℂ (fun s : ℂ => eulerHalf X (1 - s)) s :=
    (differentiableAt_eulerHalf X (re_one_sub_pos h1)).comp s (differentiableAt_id.const_sub 1)
  exact ((hG1.mul hG2).mul hE1).div (differentiableAt_eulerHalf X h0) (eulerHalf_ne_zero X h0)

/-- The Euler half has real coefficients. -/
theorem eulerHalf_conj (X : ℕ) (s : ℂ) : eulerHalf X (conj s) = conj (eulerHalf X s) := by
  unfold eulerHalf
  rw [map_prod]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  have harg : (p : ℂ).arg ≠ Real.pi := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have h : (p : ℂ) ^ (-conj s) = conj ((p : ℂ) ^ (-s)) := by
    rw [show -conj s = conj (-s) by simp, Complex.cpow_conj _ _ harg]
    simp
  rw [map_inv₀, map_sub, map_one, h]

lemma one_sub_line (t : ℝ) : 1 - (1 / 2 + t * Complex.I) = conj (1 / 2 + t * Complex.I) := by
  apply Complex.ext <;> norm_num

/-- **On the critical line the ratio is the sieve phase:** `R_X(1/2+it) = exp(-2 i Φ_X(t))`. -/
theorem selfRatio_on_line (X : ℕ) (t : ℝ) :
    selfRatio X (1 / 2 + t * Complex.I) =
      Complex.exp (-(2 * (zetaSievePhase X t : ℂ)) * Complex.I) := by
  set s : ℂ := 1 / 2 + t * Complex.I with hs
  have hre : 0 < s.re := by simp [hs]
  set G := Complex.Gammaℝ s with hGdef
  set E := eulerHalf X s with hEdef
  have hG0 : G ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hE0 : E ≠ 0 := eulerHalf_ne_zero X hre
  have hGn : (‖G‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hG0)
  have hEn : (‖E‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hE0)
  set θ := rsTheta t with hθ
  set Φ := zetaSievePhase X t with hΦ
  -- polar forms
  have hGp : G = (‖G‖ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [hθ, rsTheta_phase t, ← hs, ← hGdef]; field_simp
  have hEp : E * Complex.exp (θ * Complex.I) = (‖E‖ : ℂ) * Complex.exp (Φ * Complex.I) := by
    have := eulerHalf_phase X t
    rw [← hs, ← hEdef, ← hΦ, ← hθ] at this
    linear_combination -this
  have hconjexp : ∀ x : ℝ, conj (Complex.exp (x * Complex.I)) = Complex.exp (-(x * Complex.I)) := by
    intro x; rw [← Complex.exp_conj]; simp
  -- the two factors
  have hchi : chiZ s = conj G / G := by
    unfold chiZ; rw [one_sub_line t, ← hs, Gammaℝ_conj, ← hGdef]; ring
  have hEratio : eulerHalf X (1 - s) / E = conj E / E := by rw [hs, one_sub_line t, eulerHalf_conj]
  have h1 : conj G / G = Complex.exp (-(2 * θ) * Complex.I) := by
    rw [hGp, map_mul, Complex.conj_ofReal, hconjexp]
    field_simp
    rw [← Complex.exp_add]; congr 1; ring
  have hEp' : E = (‖E‖ : ℂ) * Complex.exp (Φ * Complex.I) * Complex.exp (-(θ * Complex.I)) := by
    have hx : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc E = E * Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) := by
            rw [mul_assoc, hx, mul_one]
      _ = _ := by rw [hEp]
  have h2 : conj E / E = Complex.exp ((2 * θ - 2 * Φ) * Complex.I) := by
    rw [hEp', map_mul, map_mul, Complex.conj_ofReal, hconjexp, ← Complex.exp_conj]
    have hc : conj (-(θ * Complex.I)) = θ * Complex.I := by simp
    rw [hc]
    field_simp
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hEr : eulerHalf X (1 - s) / eulerHalf X s = conj E / E := hEratio
  unfold selfRatio
  rw [mul_div_assoc, hEr, hchi, h1, h2, ← Complex.exp_add]
  congr 1; ring

/-- **Teeth are the points where `R_X = -1`.** -/
theorem selfRatio_eq_neg_one_iff (X : ℕ) (t : ℝ) :
    selfRatio X (1 / 2 + t * Complex.I) = -1 ↔
      ∃ k : ℤ, zetaSievePhase X t = (2 * k + 1) * Real.pi / 2 := by
  rw [selfRatio_on_line, ← Real.cos_eq_zero_iff]
  set Φ := zetaSievePhase X t
  have he : Complex.exp (-(2 * (Φ : ℂ)) * Complex.I) =
      (Real.cos (2 * Φ) : ℂ) - (Real.sin (2 * Φ) : ℂ) * Complex.I := by
    rw [show -(2 * (Φ : ℂ)) * Complex.I = ((-(2 * Φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [he]
  constructor
  · intro h
    have hr0 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.one_re, mul_zero, sub_zero, mul_one] at hr0
    have hr : Real.cos (2 * Φ) = -1 := by linarith
    have : Real.cos Φ ^ 2 = 0 := by rw [Real.cos_two_mul] at hr; nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · intro h
    have hc : Real.cos (2 * Φ) = -1 := by rw [Real.cos_two_mul, h]; ring
    have hs : Real.sin (2 * Φ) = 0 := by rw [Real.sin_two_mul, h]; ring
    rw [hc, hs]; push_cast; ring

/-- The unbalanced self-interference (mirror weighted by `lam`). -/
noncomputable def unbalanced (X : ℕ) (lam : ℂ) (s : ℂ) : ℂ :=
  eulerHalf X s + lam * chiZ s * eulerHalf X (1 - s)

/-- **Unbalanced zeros are the points where `R_X = -1/λ`.** -/
theorem unbalanced_eq_zero_iff (X : ℕ) {lam : ℂ} (hlam : lam ≠ 0) {s : ℂ} (h0 : 0 < s.re) :
    unbalanced X lam s = 0 ↔ selfRatio X s = -1 / lam := by
  have hE : eulerHalf X s ≠ 0 := eulerHalf_ne_zero X h0
  unfold unbalanced selfRatio
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; field_simp at h; linear_combination h

/-- **The robust target.** On every window, for all late depths, the self-interference ratio stays
bounded by `M` within `Ξ / log X` of the critical line. -/
def RatioBounded (M Ξ : ℝ) : Prop :=
  ∀ a b : ℝ, 1 ≤ a → ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc a b, ∀ s : ℂ,
    ‖s - (1 / 2 + t * Complex.I)‖ ≤ Ξ / Real.log X → ‖selfRatio X s‖ ≤ M

/-- The uncompensated robust target. Refuted by `not_robustTarget` (ζ's pole); see `CompTarget`. -/
def RobustTarget : Prop := ∃ M Ξ : ℝ, 0 < Ξ ∧ RatioBounded M Ξ

/-- **Cauchy estimate: bounded ratio ⇒ the sieve's unit phasor moves at speed `O(log X)`.** -/
theorem ratioBounded_phasor_speed {M Ξ : ℝ} (hΞ : 0 < Ξ) (h : RatioBounded M Ξ) :
    ∀ a b : ℝ, 1 ≤ a → ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun τ : ℝ => Complex.exp (-(2 * (zetaSievePhase X τ : ℂ)) * Complex.I))
        (deriv (selfRatio X) (1 / 2 + t * Complex.I) * Complex.I) t ∧
      ‖deriv (selfRatio X) (1 / 2 + t * Complex.I)‖ ≤ M * Real.log X / Ξ := by
  intro a b ha
  have hlog : ∀ᶠ X : ℕ in atTop, 2 * Ξ < Real.log X := by
    have : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact this.eventually_gt_atTop (2 * Ξ)
  filter_upwards [h a b ha, hlog] with X hX hL t ht
  have hLpos : 0 < Real.log X := by linarith
  set ρ := Ξ / Real.log X with hρ
  have hρpos : 0 < ρ := div_pos hΞ hLpos
  have hρhalf : ρ < 1 / 2 := by
    rw [hρ, div_lt_iff₀ hLpos]; linarith
  set c : ℂ := 1 / 2 + t * Complex.I with hc
  -- the closed ball of radius ρ around c lies in the strip
  have hball : Metric.closedBall c ρ ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1} := by
    intro s hs
    have hd : |s.re - c.re| ≤ ρ := by
      calc |s.re - c.re| = |(s - c).re| := by simp
        _ ≤ ‖s - c‖ := Complex.abs_re_le_norm _
        _ ≤ ρ := by simpa [dist_eq_norm] using hs
    have hcr : c.re = 1 / 2 := by simp [hc]
    rw [hcr] at hd
    constructor
    · linarith [abs_le.mp hd]
    · linarith [abs_le.mp hd]
  have hdiff : DifferentiableOn ℂ (selfRatio X) (Metric.closedBall c ρ) :=
    (differentiableOn_selfRatio X).mono hball
  have hcl : DiffContOnCl ℂ (selfRatio X) (Metric.ball c ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hρpos.ne']; exact hdiff
  have hbound : ∀ z ∈ Metric.sphere c ρ, ‖selfRatio X z‖ ≤ M := by
    intro z hz
    exact hX t ht z (by rw [mem_sphere_iff_norm] at hz; rw [hz])
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρpos hcl hbound
  refine ⟨?_, ?_⟩
  · -- chain rule along the line, and `R_X = exp(-2 i Φ_X)` there
    have hdc : DifferentiableAt ℂ (selfRatio X) c :=
      (hdiff c (Metric.mem_closedBall_self hρpos.le)).differentiableAt
        (Metric.closedBall_mem_nhds c hρpos)
    have hline : HasDerivAt (fun τ : ℝ => (1 / 2 : ℂ) + (τ : ℂ) * Complex.I) Complex.I t := by
      have := ((hasDerivAt_id (t : ℝ)).ofReal_comp).mul_const Complex.I
      simpa using this.const_add (1 / 2 : ℂ)
    have hfun : (fun τ : ℝ => Complex.exp (-(2 * (zetaSievePhase X τ : ℂ)) * Complex.I))
        = (selfRatio X) ∘ (fun τ : ℝ => (1 / 2 : ℂ) + (τ : ℂ) * Complex.I) := by
      funext τ; simp only [Function.comp, selfRatio_on_line]
    rw [hfun]
    exact hdc.hasDerivAt.comp t hline
  · calc ‖deriv (selfRatio X) c‖ ≤ M / ρ := hest
      _ = M * Real.log X / Ξ := by rw [hρ]; field_simp

end Generations
