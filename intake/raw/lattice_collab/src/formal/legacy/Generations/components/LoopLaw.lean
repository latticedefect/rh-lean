import Mathlib

/-!
# The loop law (V61)

The σ-trail `t ↦ ∫ ζ(σ + iu) du` turns at the rate `Re (ζ'/ζ)(σ + it)` (its heading is `arg ζ`). On the critical line
this rate and the bending at each touchdown are fixed by the lens `Γ_ℝ`:

* `completed_crit_deriv_re`: `Re Λ'(1/2 + it) = 0`, and `completed_crit_deriv2_im`: `Im Λ''(1/2 + it) = 0`
  (`Λ` is real on the line, so its `t`-derivatives are real).
* `re_logDeriv_zeta_crit`: **heading-rate law.** Off the zeros, `Re (ζ'/ζ)(1/2 + it) = -Re (Γ_ℝ'/Γ_ℝ)(1/2 + it)`.
* `re_zeta_deriv2_div_deriv`: **touchdown law.** At a simple zero `ρ = 1/2 + iγ`,
  `Re (ζ''(ρ)/ζ'(ρ)) = -2 Re (Γ_ℝ'/Γ_ℝ)(ρ)`.
-/

open Complex Real Set Filter Topology

namespace Generations

/-- A real-valued curve has a real derivative. -/
lemma loop_im_hasDerivAt_eq_zero {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : ∀ y, (f y).im = 0)
    (h : HasDerivAt f f' x) : f'.im = 0 := by
  have h1 : HasDerivAt (fun y => (f y).im) f'.im x := by
    simpa using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h)
  have h2 : HasDerivAt (fun y => (f y).im) 0 x := by
    simpa [hf] using hasDerivAt_const x (0 : ℝ)
  exact h1.unique h2

lemma loop_crit_ne_zero (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
  intro h; have := congrArg re h; simp at this

lemma loop_crit_ne_one (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
  intro h; have := congrArg re h; norm_num at this

lemma loop_crit_re (t : ℝ) : 0 < (1 / 2 + (t : ℂ) * I).re := by simp

lemma loop_hasDerivAt_crit (t : ℝ) : HasDerivAt (fun t : ℝ => (1 / 2 + (t : ℂ) * I)) I t := by
  have := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)
  simpa using this

lemma loop_analyticAt_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    AnalyticAt ℂ completedRiemannZeta s := by
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.Finite.isClosed (by simp)).isOpen_compl
  have hd : DifferentiableOn ℂ completedRiemannZeta ({0, 1}ᶜ : Set ℂ) := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt
  exact hd.analyticAt (hU.mem_nhds (by simp [h0, h1]))

lemma loop_analyticAt_zeta {s : ℂ} (h1 : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hd.analyticAt (hU.mem_nhds h1)

lemma loop_analyticAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have e : ((fun z => (Gammaℝ z)⁻¹)⁻¹ : ℂ → ℂ) = Gammaℝ := by funext z; simp
  rwa [e] at h

/-- `Λ'(1/2 + it)` is purely imaginary. -/
theorem completed_crit_deriv_re (t : ℝ) :
    (deriv completedRiemannZeta (1 / 2 + (t : ℂ) * I)).re = 0 := by
  have hA := loop_analyticAt_completed (loop_crit_ne_zero t) (loop_crit_ne_one t)
  have h := hA.differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)
  have := loop_im_hasDerivAt_eq_zero
    (f := completedRiemannZeta ∘ fun t : ℝ => (1 / 2 + (t : ℂ) * I))
    (fun y => completedRiemannZeta_critical_real y) h
  simpa using this

/-- `Λ''(1/2 + it)` is real. -/
theorem completed_crit_deriv2_im (t : ℝ) :
    (deriv (deriv completedRiemannZeta) (1 / 2 + (t : ℂ) * I)).im = 0 := by
  have hA := loop_analyticAt_completed (loop_crit_ne_zero t) (loop_crit_ne_one t)
  have h := (hA.deriv.differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)).mul_const I
  have hreal : ∀ y : ℝ, ((deriv completedRiemannZeta ∘ fun t : ℝ => (1 / 2 + (t : ℂ) * I)) y * I).im = 0 := by
    intro y
    rw [Function.comp_apply, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    exact completed_crit_deriv_re y
  have := loop_im_hasDerivAt_eq_zero hreal h
  simpa [mul_assoc] using this

/-- Near a point of `Re s > 0`, `Λ = Γ_ℝ · ζ`. -/
lemma loop_completed_eventuallyEq {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta =ᶠ[𝓝 s] fun z => Gammaℝ z * riemannZeta z := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact completed_eq_Gammaℝ_mul hz

/-- `Λ' = Γ_ℝ' ζ + Γ_ℝ ζ'` near any point of `Re s > 0`, `s ≠ 1`. -/
lemma loop_deriv_completed_eventuallyEq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    deriv completedRiemannZeta =ᶠ[𝓝 s]
      fun z => deriv Gammaℝ z * riemannZeta z + Gammaℝ z * deriv riemannZeta z := by
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  filter_upwards [hU.mem_nhds ⟨hs, h1⟩] with z hz
  rw [(loop_completed_eventuallyEq hz.1).deriv_eq]
  exact deriv_mul (loop_analyticAt_Gammaℝ hz.1).differentiableAt
    (loop_analyticAt_zeta hz.2).differentiableAt

/-- **Heading-rate law.** Off the zeros, `Re (ζ'/ζ) = -Re (Γ_ℝ'/Γ_ℝ)` on the critical line. -/
theorem re_logDeriv_zeta_crit (t : ℝ) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    (deriv riemannZeta (1 / 2 + (t : ℂ) * I) / riemannZeta (1 / 2 + (t : ℂ) * I)).re =
      -(deriv Gammaℝ (1 / 2 + (t : ℂ) * I) / Gammaℝ (1 / 2 + (t : ℂ) * I)).re := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hsdef
  have hs : 0 < s.re := loop_crit_re t
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s := completed_eq_Gammaℝ_mul hs
  have hΛ' : deriv completedRiemannZeta s = deriv Gammaℝ s * riemannZeta s + Gammaℝ s * deriv riemannZeta s :=
    (loop_deriv_completed_eventuallyEq hs (loop_crit_ne_one t)).eq_of_nhds
  have hre : (deriv completedRiemannZeta s).re = 0 := completed_crit_deriv_re t
  have him : (completedRiemannZeta s).im = 0 := completedRiemannZeta_critical_real t
  -- Λ'/Λ = Γ'/Γ + ζ'/ζ has real part 0
  have hsplit : deriv completedRiemannZeta s / completedRiemannZeta s =
      deriv Gammaℝ s / Gammaℝ s + deriv riemannZeta s / riemannZeta s := by
    rw [hΛ', hΛ]; field_simp
  have hzero : (deriv completedRiemannZeta s / completedRiemannZeta s).re = 0 := by
    rw [Complex.div_re, hre, him]; simp
  rw [hsplit, Complex.add_re] at hzero
  linarith

/-- **Touchdown law.** At a simple zero on the critical line, `Re (ζ''/ζ') = -2 Re (Γ_ℝ'/Γ_ℝ)`. -/
theorem re_zeta_deriv2_div_deriv (t : ℝ) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) = 0)
    (hz' : deriv riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    (deriv (deriv riemannZeta) (1 / 2 + (t : ℂ) * I) / deriv riemannZeta (1 / 2 + (t : ℂ) * I)).re =
      -2 * (deriv Gammaℝ (1 / 2 + (t : ℂ) * I) / Gammaℝ (1 / 2 + (t : ℂ) * I)).re := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hsdef
  have hs : 0 < s.re := loop_crit_re t
  have h1 : s ≠ 1 := loop_crit_ne_one t
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have aG := loop_analyticAt_Gammaℝ hs
  have aZ := loop_analyticAt_zeta h1
  -- Λ' and Λ'' at s
  have hΛ' : deriv completedRiemannZeta s = deriv Gammaℝ s * riemannZeta s + Gammaℝ s * deriv riemannZeta s :=
    (loop_deriv_completed_eventuallyEq hs h1).eq_of_nhds
  have hΛ'' : deriv (deriv completedRiemannZeta) s =
      deriv (deriv Gammaℝ) s * riemannZeta s + deriv Gammaℝ s * deriv riemannZeta s +
        (deriv Gammaℝ s * deriv riemannZeta s + Gammaℝ s * deriv (deriv riemannZeta) s) := by
    rw [(loop_deriv_completed_eventuallyEq hs h1).deriv_eq]
    have d1 : HasDerivAt (fun z => deriv Gammaℝ z * riemannZeta z)
        (deriv (deriv Gammaℝ) s * riemannZeta s + deriv Gammaℝ s * deriv riemannZeta s) s :=
      aG.deriv.differentiableAt.hasDerivAt.mul aZ.differentiableAt.hasDerivAt
    have d2 : HasDerivAt (fun z => Gammaℝ z * deriv riemannZeta z)
        (deriv Gammaℝ s * deriv riemannZeta s + Gammaℝ s * deriv (deriv riemannZeta) s) s :=
      aG.differentiableAt.hasDerivAt.mul aZ.deriv.differentiableAt.hasDerivAt
    exact (d1.add d2).deriv
  rw [hz] at hΛ' hΛ''
  simp only [mul_zero, zero_add] at hΛ' hΛ''
  have hre : (deriv completedRiemannZeta s).re = 0 := completed_crit_deriv_re t
  have him : (deriv (deriv completedRiemannZeta) s).im = 0 := completed_crit_deriv2_im t
  have hΛ'0 : deriv completedRiemannZeta s ≠ 0 := by rw [hΛ']; exact mul_ne_zero hG hz'
  have hsplit : deriv (deriv completedRiemannZeta) s / deriv completedRiemannZeta s =
      2 * (deriv Gammaℝ s / Gammaℝ s) + deriv (deriv riemannZeta) s / deriv riemannZeta s := by
    rw [hΛ', hΛ'']; field_simp; ring
  have hzero : (deriv (deriv completedRiemannZeta) s / deriv completedRiemannZeta s).re = 0 := by
    rw [Complex.div_re, hre, him]; simp
  rw [hsplit, Complex.add_re] at hzero
  have e : (2 * (deriv Gammaℝ s / Gammaℝ s)).re = 2 * (deriv Gammaℝ s / Gammaℝ s).re := by
    simp [Complex.mul_re]
  rw [e] at hzero
  linarith

/-! ### The lens is positive: `Re (Γ_ℝ'/Γ_ℝ)(σ + it) ≥ ½ log (t/2π) - 1/t²` -/

/-- Exact log-modulus of Euler's approximant `gammaRSeq (σ + it) n`. -/
noncomputable def rhoSeq (n : ℕ) (t σ : ℝ) : ℝ :=
  -(σ / 2) * Real.log π + σ / 2 * Real.log n + Real.log (n.factorial) -
    ∑ j ∈ Finset.range (n + 1), 1 / 2 * Real.log ((σ / 2 + j) ^ 2 + t ^ 2 / 4)

/-- Its exact `σ`-speed. -/
noncomputable def rhoSeqDeriv (n : ℕ) (t σ : ℝ) : ℝ :=
  -(1 / 2) * Real.log π + 1 / 2 * Real.log n -
    ∑ j ∈ Finset.range (n + 1), (2 * j + σ) / ((2 * j + σ) ^ 2 + t ^ 2)

lemma loop_factor_norm (σ t : ℝ) (j : ℕ) :
    ‖((σ : ℂ) + t * I) / 2 + j‖ = Real.sqrt ((σ / 2 + j) ^ 2 + t ^ 2 / 4) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp
  ring

lemma log_norm_gammaRSeq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) (σ : ℝ) :
    Real.log ‖gammaRSeq ((σ : ℂ) + t * I) n‖ = rhoSeq n t σ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ j : ℕ, 0 < (σ / 2 + j) ^ 2 + t ^ 2 / 4 := fun j => by positivity
  have h1 : ‖(π : ℂ) ^ (-((σ : ℂ) + t * I) / 2)‖ = π ^ (-(σ / 2)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos]
    congr 1
    simp
    ring
  have h2 : ‖(n : ℂ) ^ (((σ : ℂ) + t * I) / 2)‖ = (n : ℝ) ^ (σ / 2) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    congr 1
    simp
  have h3 : ‖∏ j ∈ Finset.range (n + 1), (((σ : ℂ) + t * I) / 2 + j)‖ =
      ∏ j ∈ Finset.range (n + 1), Real.sqrt ((σ / 2 + j) ^ 2 + t ^ 2 / 4) := by
    rw [norm_prod]
    exact Finset.prod_congr rfl (fun j _ => loop_factor_norm σ t j)
  have hsq : ∀ j : ℕ, 0 < Real.sqrt ((σ / 2 + j) ^ 2 + t ^ 2 / 4) := fun j => Real.sqrt_pos.mpr (hpos j)
  have hP : 0 < ∏ j ∈ Finset.range (n + 1), Real.sqrt ((σ / 2 + j) ^ 2 + t ^ 2 / 4) :=
    Finset.prod_pos (fun j _ => hsq j)
  unfold gammaRSeq Complex.GammaSeq
  rw [norm_mul, norm_div, norm_mul, h1, h2, h3, Complex.norm_natCast]
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hP.ne',
    Real.log_mul (by positivity) hf.ne', Real.log_rpow pi_pos, Real.log_rpow hn0,
    Real.log_prod (fun j _ => (hsq j).ne')]
  unfold rhoSeq
  have hs : ∀ j ∈ Finset.range (n + 1), Real.log (Real.sqrt ((σ / 2 + j) ^ 2 + t ^ 2 / 4)) =
      1 / 2 * Real.log ((σ / 2 + j) ^ 2 + t ^ 2 / 4) := by
    intro j _
    rw [Real.log_sqrt (hpos j).le]
    ring
  rw [Finset.sum_congr rfl hs]
  ring

lemma hasDerivAt_rhoSeq (n : ℕ) {t : ℝ} (ht : t ≠ 0) (σ : ℝ) :
    HasDerivAt (rhoSeq n t) (rhoSeqDeriv n t σ) σ := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      HasDerivAt (fun σ : ℝ => 1 / 2 * Real.log ((σ / 2 + j) ^ 2 + t ^ 2 / 4))
        ((2 * j + σ) / ((2 * j + σ) ^ 2 + t ^ 2)) σ := by
    intro j _
    have hpos : 0 < (σ / 2 + j) ^ 2 + t ^ 2 / 4 := by positivity
    have hin : HasDerivAt (fun σ : ℝ => (σ / 2 + j) ^ 2 + t ^ 2 / 4) (2 * (σ / 2 + j) * (1 / 2)) σ := by
      have h0 : HasDerivAt (fun σ : ℝ => σ / 2 + j) (1 / 2) σ := by
        simpa using ((hasDerivAt_id σ).div_const 2).add_const (j : ℝ)
      have := (h0.pow 2).add_const (t ^ 2 / 4)
      convert this using 1
      push_cast
      ring
    have := (hin.log hpos.ne').const_mul (1 / 2)
    convert this using 1
    have h4 : (2 * (j : ℝ) + σ) ^ 2 + t ^ 2 = 4 * ((σ / 2 + j) ^ 2 + t ^ 2 / 4) := by ring
    rw [h4]
    field_simp
    ring
  have hs := HasDerivAt.fun_sum hterm
  have h1 : HasDerivAt (fun σ : ℝ => -(σ / 2) * Real.log π) (-(1 / 2) * Real.log π) σ := by
    simpa using (((hasDerivAt_id σ).div_const 2).neg).mul_const (Real.log π)
  have h2 : HasDerivAt (fun σ : ℝ => σ / 2 * Real.log n) (1 / 2 * Real.log n) σ := by
    simpa using ((hasDerivAt_id σ).div_const 2).mul_const (Real.log n)
  have := ((h1.add h2).add_const (Real.log n.factorial)).sub hs
  exact this

/-- The `σ`-speed sum, telescoped (the lens bound with `1/2` replaced by `σ`). -/
lemma loop_sum_le {t σ : ℝ} (ht : 1 ≤ t) (hσ : 0 ≤ σ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + σ) / ((2 * j + σ) ^ 2 + t ^ 2) ≤
      1 / 4 * Real.log ((2 * n + σ + 1) ^ 2 + t ^ 2) - 1 / 4 * Real.log ((σ - 1) ^ 2 + t ^ 2) +
        1 / ((σ - 1) ^ 2 + t ^ 2) := by
  set F : ℕ → ℝ := fun j =>
    1 / 4 * Real.log ((2 * (j : ℝ) + σ - 1) ^ 2 + t ^ 2) - 1 / ((2 * (j : ℝ) + σ - 1) ^ 2 + t ^ 2)
    with hF
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (2 * (j : ℝ) + σ) / ((2 * j + σ) ^ 2 + t ^ 2) ≤ F (j + 1) - F j := by
    intro j _
    have e1 : 2 * ((j + 1 : ℕ) : ℝ) + σ - 1 = (2 * j + σ) + 1 := by push_cast; ring
    simp only [hF, e1]
    exact lens_term_le (by positivity) ht
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_range_sub F (n + 1)] at hsum
  have hF0 : F 0 = 1 / 4 * Real.log ((σ - 1) ^ 2 + t ^ 2) - 1 / ((σ - 1) ^ 2 + t ^ 2) := by
    simp only [hF]; norm_num
  have hFn : F (n + 1) ≤ 1 / 4 * Real.log ((2 * n + σ + 1) ^ 2 + t ^ 2) := by
    simp only [hF]
    have e : 2 * ((n + 1 : ℕ) : ℝ) + σ - 1 = 2 * n + σ + 1 := by push_cast; ring
    rw [e]
    have : 0 ≤ 1 / ((2 * (n : ℝ) + σ + 1) ^ 2 + t ^ 2) := by positivity
    linarith
  linarith

lemma rhoSeqDeriv_ge (n : ℕ) {t σ : ℝ} (ht : 1 ≤ t) (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) :
    -(1 / 2) * Real.log π + 1 / 2 * Real.log n - 1 / 4 * Real.log ((2 * n + 3) ^ 2 + t ^ 2) +
      1 / 2 * Real.log t - 1 / t ^ 2 ≤ rhoSeqDeriv n t σ := by
  unfold rhoSeqDeriv
  have hs := loop_sum_le ht hσ0 n
  have ht0 : 0 < t := by linarith
  have h1 : Real.log ((2 * n + σ + 1) ^ 2 + t ^ 2) ≤ Real.log ((2 * n + 3) ^ 2 + t ^ 2) :=
    Real.log_le_log (by positivity) (by
      have : 0 ≤ (2 * (n : ℝ) + σ + 1) := by positivity
      nlinarith)
  have h2 : 1 / 2 * Real.log t ≤ 1 / 4 * Real.log ((σ - 1) ^ 2 + t ^ 2) := by
    have e : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; push_cast; ring
    have : Real.log (t ^ 2) ≤ Real.log ((σ - 1) ^ 2 + t ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (σ - 1)])
    linarith
  have h3 : 1 / ((σ - 1) ^ 2 + t ^ 2) ≤ 1 / t ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (σ - 1)])
  linarith

theorem rhoSeq_rate (n : ℕ) {t : ℝ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (-(1 / 2) * Real.log π + 1 / 2 * Real.log n - 1 / 4 * Real.log ((2 * n + 3) ^ 2 + t ^ 2) +
      1 / 2 * Real.log t - 1 / t ^ 2) * (b - a) ≤ rhoSeq n t b - rhoSeq n t a := by
  have ht0 : t ≠ 0 := by linarith
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hasDerivAt_rhoSeq n ht0 x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_rhoSeq n ht0 x).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) a ⟨le_refl a, hab⟩ b ⟨hab, le_refl b⟩ hab
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rhoSeq n ht0 x).deriv]
  exact rhoSeqDeriv_ge n ht (by linarith [hx.1]) (by linarith [hx.2])

lemma loop_tendsto_log_ratio (b : ℝ) :
    Tendsto (fun n : ℕ => 1 / 2 * Real.log n - 1 / 4 * Real.log ((2 * n + 3) ^ 2 + b ^ 2))
      atTop (𝓝 (-(1 / 2) * Real.log 2)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hq : Tendsto (fun n : ℕ => (2 + 3 * (1 / (n : ℝ))) ^ 2 + b ^ 2 * (1 / (n : ℝ)) ^ 2)
      atTop (𝓝 ((2 + 3 * 0) ^ 2 + b ^ 2 * 0 ^ 2)) :=
    (((tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul h0)).pow 2).add
      ((tendsto_const_nhds (x := b ^ 2)).mul (h0.pow 2))
  have hlog := (hq.log (by norm_num)).const_mul (-1 / 4)
  have hlim : -1 / 4 * Real.log ((2 + 3 * 0) ^ 2 + b ^ 2 * 0 ^ 2) = -(1 / 2) * Real.log 2 := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlim] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ : (2 + 3 * (1 / (n : ℝ))) ^ 2 + b ^ 2 * (1 / (n : ℝ)) ^ 2 =
      ((2 * n + 3) ^ 2 + b ^ 2) / (n : ℝ) ^ 2 := by
    field_simp
  rw [hQ, Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- **`|Γ_ℝ(σ + it)|` grows in `σ` at log-rate at least `½ log (t/2π) - 1/t²`** (integrated form). -/
theorem logNorm_Gammaℝ_rate {t : ℝ} (ht : 1 ≤ t) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2) :
    (1 / 2 * Real.log (t / (2 * π)) - 1 / t ^ 2) * (b - a) ≤
      Real.log ‖Gammaℝ ((b : ℂ) + t * I)‖ - Real.log ‖Gammaℝ ((a : ℂ) + t * I)‖ := by
  have ht0 : t ≠ 0 := by linarith
  have hlimit : ∀ σ : ℝ, 0 < σ → Tendsto (fun n => rhoSeq n t σ) atTop
      (𝓝 (Real.log ‖Gammaℝ ((σ : ℂ) + t * I)‖)) := by
    intro σ hσ
    have hG : Gammaℝ ((σ : ℂ) + t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa using hσ)
    have h := ((tendsto_gammaRSeq ((σ : ℂ) + t * I)).norm).log (norm_ne_zero_iff.mpr hG)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact log_norm_gammaRSeq hn ht0 σ
  have hL := (((((loop_tendsto_log_ratio t).const_add (-(1 / 2) * Real.log π)).add_const
    (1 / 2 * Real.log t)).sub_const (1 / t ^ 2)).mul_const (b - a))
  have hR := (hlimit b (by linarith)).sub (hlimit a ha)
  have h := le_of_tendsto_of_tendsto' hL hR (fun n => by
    have := rhoSeq_rate n ht ha.le hab hb
    linarith)
  have e : Real.log (t / (2 * π)) = Real.log t - Real.log 2 - Real.log π := by
    rw [Real.log_div (by linarith) (by positivity), Real.log_mul (by norm_num) pi_pos.ne']; ring
  rw [e]
  linarith

/-- `σ ↦ log |Γ_ℝ(σ + it)|` has derivative `Re (Γ_ℝ'/Γ_ℝ)`. -/
lemma hasDerivAt_logNorm_Gammaℝ {t σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun x : ℝ => Real.log ‖Gammaℝ ((x : ℂ) + t * I)‖)
      (deriv Gammaℝ ((σ : ℂ) + t * I) / Gammaℝ ((σ : ℂ) + t * I)).re σ := by
  set s : ℂ := (σ : ℂ) + t * I with hsdef
  have hs : 0 < s.re := by simpa [hsdef] using hσ
  have g0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hpath : HasDerivAt (fun x : ℝ => (x : ℂ) + t * I) 1 σ := by
    simpa using (hasDerivAt_id σ).ofReal_comp.add_const ((t : ℂ) * I)
  have hG : HasDerivAt (fun x : ℝ => Gammaℝ ((x : ℂ) + t * I)) (deriv Gammaℝ s) σ := by
    have := (loop_analyticAt_Gammaℝ hs).differentiableAt.hasDerivAt.comp σ hpath
    simpa using this
  have hH : HasDerivAt (fun x : ℝ => Gammaℝ ((x : ℂ) + t * I) / Gammaℝ s) (deriv Gammaℝ s / Gammaℝ s) σ :=
    hG.div_const _
  have hslit : Gammaℝ ((σ : ℂ) + t * I) / Gammaℝ s ∈ slitPlane := by
    rw [← hsdef, div_self g0]; exact one_mem_slitPlane
  have hlog := hH.clog_real hslit
  have hre : HasDerivAt (fun x : ℝ => (Complex.log (Gammaℝ ((x : ℂ) + t * I) / Gammaℝ s)).re)
      ((deriv Gammaℝ s / Gammaℝ s / (Gammaℝ ((σ : ℂ) + t * I) / Gammaℝ s)).re) σ := by
    simpa using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hlog)
  have hval : deriv Gammaℝ s / Gammaℝ s / (Gammaℝ ((σ : ℂ) + t * I) / Gammaℝ s) =
      deriv Gammaℝ s / Gammaℝ s := by
    rw [← hsdef, div_self g0, div_one]
  rw [hval] at hre
  have hev : (fun x : ℝ => Real.log ‖Gammaℝ ((x : ℂ) + t * I)‖) =ᶠ[𝓝 σ]
      fun x : ℝ => (Complex.log (Gammaℝ ((x : ℂ) + t * I) / Gammaℝ s)).re + Real.log ‖Gammaℝ s‖ := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hσ] with x hx
    have gx : Gammaℝ ((x : ℂ) + t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa using hx)
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr gx) (norm_ne_zero_iff.mpr g0)]
    ring
  exact (hre.add_const _).congr_of_eventuallyEq hev

/-- **The lens bound.** For `t ≥ 1` and `0 < σ < 2`: `Re (Γ_ℝ'/Γ_ℝ)(σ + it) ≥ ½ log (t/2π) - 1/t²`. -/
theorem lens_re_logDeriv_ge {t σ : ℝ} (ht : 1 ≤ t) (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    1 / 2 * Real.log (t / (2 * π)) - 1 / t ^ 2 ≤
      (deriv Gammaℝ ((σ : ℂ) + t * I) / Gammaℝ ((σ : ℂ) + t * I)).re := by
  have hd := (hasDerivAt_logNorm_Gammaℝ (t := t) hσ0).tendsto_slope_zero_right
  apply ge_of_tendsto hd
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 - σ by linarith)] with h hh
  have hrate := logNorm_Gammaℝ_rate ht hσ0 (show σ ≤ σ + h by linarith [hh.1]) (by linarith [hh.2])
  have e : ((σ + h : ℝ) : ℂ) = (σ : ℂ) + (h : ℂ) := by push_cast; ring
  rw [smul_eq_mul, le_inv_mul_iff₀ hh.1]
  have e2 : (σ + h - σ) = h := by ring
  rw [e2] at hrate
  push_cast at hrate ⊢
  linarith

/-! ### Consequences on the critical line, and when a trail is simple -/

/-- The lens bound is positive from `t = 7` on. -/
lemma lens_bound_pos {t : ℝ} (ht : 7 ≤ t) : 0 < 1 / 2 * Real.log (t / (2 * π)) - 1 / t ^ 2 := by
  have hπ := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h1 : (11 / 10 : ℝ) ≤ t / (2 * π) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : Real.log (10 / 11) ≤ 10 / 11 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2' : Real.log (10 / 11 : ℝ) = -Real.log (11 / 10) := by
    rw [show (10 / 11 : ℝ) = (11 / 10)⁻¹ by norm_num, Real.log_inv]
  have h3 : Real.log (11 / 10) ≤ Real.log (t / (2 * π)) := Real.log_le_log (by norm_num) h1
  have h4 : 1 / t ^ 2 ≤ 1 / 49 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- **The σ = ½ trail turns clockwise between touchdowns**, at least at the lens speed. -/
theorem crit_heading_rate_le {t : ℝ} (ht : 7 ≤ t) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    (deriv riemannZeta (1 / 2 + (t : ℂ) * I) / riemannZeta (1 / 2 + (t : ℂ) * I)).re ≤
      -(1 / 2 * Real.log (t / (2 * π)) - 1 / t ^ 2) ∧
    (deriv riemannZeta (1 / 2 + (t : ℂ) * I) / riemannZeta (1 / 2 + (t : ℂ) * I)).re < 0 := by
  have hL := lens_re_logDeriv_ge (σ := 1 / 2) (by linarith) (by norm_num) (by norm_num) (t := t)
  have e : (((1 / 2 : ℝ)) : ℂ) + (t : ℂ) * I = 1 / 2 + (t : ℂ) * I := by push_cast; ring
  rw [e] at hL
  rw [re_logDeriv_zeta_crit t hz]
  have := lens_bound_pos ht
  constructor <;> linarith

/-- **Every touchdown bends clockwise:** at a simple zero `1/2 + iγ`, `γ ≥ 7`,
`Re (ζ''/ζ') ≤ -2 (½ log (γ/2π) - 1/γ²) < 0`. -/
theorem touchdown_bends_clockwise {t : ℝ} (ht : 7 ≤ t) (hz : riemannZeta (1 / 2 + (t : ℂ) * I) = 0)
    (hz' : deriv riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    (deriv (deriv riemannZeta) (1 / 2 + (t : ℂ) * I) / deriv riemannZeta (1 / 2 + (t : ℂ) * I)).re ≤
      -2 * (1 / 2 * Real.log (t / (2 * π)) - 1 / t ^ 2) ∧
    (deriv (deriv riemannZeta) (1 / 2 + (t : ℂ) * I) / deriv riemannZeta (1 / 2 + (t : ℂ) * I)).re < 0 := by
  have hL := lens_re_logDeriv_ge (σ := 1 / 2) (by linarith) (by norm_num) (by norm_num) (t := t)
  have e : (((1 / 2 : ℝ)) : ℂ) + (t : ℂ) * I = 1 / 2 + (t : ℂ) * I := by push_cast; ring
  rw [e] at hL
  rw [re_zeta_deriv2_div_deriv t hz hz']
  have := lens_bound_pos ht
  constructor <;> linarith

/-- A trail returns to a point iff the velocity integrates to zero in between: self-crossings are vanishing
integrals. -/
theorem trail_eq_iff {v : ℝ → ℂ} (hv : Continuous v) (t₁ t₂ : ℝ) :
    (∫ u in (0 : ℝ)..t₂, v u) = (∫ u in (0 : ℝ)..t₁, v u) ↔ ∫ u in t₁..t₂, v u = 0 := by
  have h := intervalIntegral.integral_interval_sub_left (μ := MeasureTheory.volume) (a := 0) (b := t₂) (c := t₁)
    (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  rw [← h, sub_eq_zero]

/-- A trail whose velocity always points into the right half-plane is simple. -/
theorem trail_injective_of_re_pos {v : ℝ → ℂ} (hv : Continuous v) (hpos : ∀ u, 0 < (v u).re) :
    Function.Injective (fun t : ℝ => ∫ u in (0 : ℝ)..t, v u) := by
  have key : ∀ t₁ t₂ : ℝ, t₁ < t₂ → ∫ u in t₁..t₂, v u ≠ 0 := by
    intro t₁ t₂ hlt h0
    have hre : ∫ u in t₁..t₂, (v u).re = (∫ u in t₁..t₂, v u).re :=
      Complex.reCLM.intervalIntegral_comp_comm (hv.intervalIntegrable _ _)
    have hp : 0 < ∫ u in t₁..t₂, (v u).re :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        ((Complex.continuous_re.comp hv).intervalIntegrable _ _) (fun u _ => hpos u) hlt
    rw [hre, h0, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  intro t₁ t₂ h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key t₁ t₂ hlt ((trail_eq_iff hv t₁ t₂).mp h.symm)
  · exact key t₂ t₁ hgt ((trail_eq_iff hv t₂ t₁).mp h)

/-- For `Re s ≥ 2`, `Re ζ(s) ≥ 2 - π²/6 > 0`. -/
theorem re_zeta_pos {s : ℂ} (hs : 2 ≤ s.re) : 0 < (riemannZeta s).re := by
  have hs1 : 1 < s.re := by linarith
  have hnorm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ s.re := by
    intro n
    rw [norm_div, norm_one, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    push_cast; ring
  have hsumR : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s.re) := by
    have := (Real.summable_one_div_nat_rpow (p := s.re)).mpr hs1
    exact (summable_nat_add_iff 1).mpr this |>.congr (fun n => by push_cast; ring)
  have hsum : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ s‖) := hsumR.congr (fun n => (hnorm n).symm)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum.of_norm.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one, Complex.add_re, Complex.one_re]
  -- the tail is bounded by Σ_{n ≥ 0} 1/(n+2)^2 = π²/6 - 1
  have htail : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ π ^ 2 / 6 - 1 := by
    have hs2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6 - 1) := by
      have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
      simpa [Finset.sum_range_succ] using this
    have hsum' : Summable (fun n : ℕ => ‖1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff 1).mpr hsum
    refine (norm_tsum_le_tsum_norm hsum').trans ?_
    rw [← hs2.tsum_eq]
    refine hsum'.tsum_le_tsum (fun n => ?_) hs2.summable
    have hn := hnorm (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hn ⊢
    rw [hn]
    have hb : (1 : ℝ) ≤ (n : ℝ) + 1 + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpow : ((n : ℝ) + 1 + 1) ^ (2 : ℝ) ≤ ((n : ℝ) + 1 + 1) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hb hs
    rw [Real.rpow_two] at hpow
    have key : 1 / ((n : ℝ) + 1 + 1) ^ s.re ≤ 1 / ((n : ℝ) + 1 + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hpow
    convert key using 3
    push_cast; ring
  have hre := (Complex.abs_re_le_norm (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s)).trans htail
  have hπ := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hπ2 : π ^ 2 / 6 - 1 < 1 := by nlinarith
  have := (abs_le.mp hre).1
  push_cast at this ⊢
  linarith

/-- **For `σ ≥ 2` the ζ trail is a simple curve.** -/
theorem zetaTrail_sigma_injective {σ : ℝ} (hσ : 2 ≤ σ) :
    Function.Injective (fun t : ℝ => ∫ u in (0 : ℝ)..t, riemannZeta ((σ : ℂ) + u * I)) := by
  have hne : ∀ u : ℝ, ((σ : ℂ) + u * I) ≠ 1 := by
    intro u h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun u : ℝ => riemannZeta ((σ : ℂ) + u * I)) := by
    refine continuous_iff_continuousAt.mpr (fun u => ?_)
    have hf : ContinuousAt (fun u : ℝ => (σ : ℂ) + u * I) u := by fun_prop
    exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (σ : ℂ) + u * I) (x := u)
      (differentiableAt_riemannZeta (hne u)).continuousAt hf
  exact trail_injective_of_re_pos hc (fun u => re_zeta_pos (by simpa using hσ))

end Generations
