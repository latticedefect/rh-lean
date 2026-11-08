import Mathlib

/-!
# Landau's theorem for Mellin integrals of nonnegative functions

For `A ≥ 0` on `(1, ∞)`, the Mellin integral `∫_{x > 1} A(x) x^{-z-1} dx` converges absolutely on a
right half-plane `Re z > c`. **Landau (1905):** if it agrees there with a function holomorphic on a
disc around the real point `c`, it already converges somewhere to the left of `c`. So the abscissa
of convergence of a nonnegative Mellin integral is a singularity, on the real axis.

* `mellinOne A z` is the integral; `mellinK A k z` carries the extra weight `(-log x)^k`.
* `integrableOn_log_pow`: the weighted integrands are integrable on `Re z > c`.
* `hasDerivAt_mellinK`: differentiation under the integral, `(mellinK A k)' = mellinK A (k+1)`.
* `differentiableOn_mellinOne`, `iteratedDeriv_mellinOne`.
* `landau_mellin`: the theorem. Proof: Taylor-expand the holomorphic extension at `σ₁ = c + r/4`;
  at the real point `σ₁ - r/2` every Taylor term is `(r/2)^k/k! · ∫ A (log x)^k x^{-σ₁-1} ≥ 0`, and
  summing under the integral (monotone convergence) gives `∫ A x^{-(σ₁ - r/2) - 1} < ∞`.
-/

open Complex Filter Topology MeasureTheory Set

namespace Generations

/-- The Mellin integral of `A` over `(1, ∞)`. -/
noncomputable def mellinOne (A : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (A x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- The Mellin integral with the extra weight `(-log x)^k`: the `k`-th derivative of `mellinOne`. -/
noncomputable def mellinK (A : ℝ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (A x : ℂ) * (-(Real.log x : ℂ)) ^ k * (x : ℂ) ^ (-z - 1)

lemma mellinOne_eq_mellinK (A : ℝ → ℝ) : mellinOne A = mellinK A 0 := by
  funext z; simp [mellinOne, mellinK]

lemma measurable_mellinK_integrand {A : ℝ → ℝ} (hAm : Measurable A) (k : ℕ) (z : ℂ) :
    Measurable (fun x : ℝ => (A x : ℂ) * (-(Real.log x : ℂ)) ^ k * (x : ℂ) ^ (-z - 1)) :=
  ((Complex.measurable_ofReal.comp hAm).mul
    ((Complex.measurable_ofReal.comp Real.measurable_log).neg.pow_const k)).mul
    (Complex.measurable_ofReal.pow_const _)

lemma norm_mellinK_integrand {A : ℝ → ℝ} (hA : ∀ x, 1 < x → 0 ≤ A x) (k : ℕ) (z : ℂ) {x : ℝ}
    (hx : 1 < x) :
    ‖(A x : ℂ) * (-(Real.log x : ℂ)) ^ k * (x : ℂ) ^ (-z - 1)‖ =
      A x * Real.log x ^ k * x ^ (-z.re - 1) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hA x hx), abs_of_nonneg hlog,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp

/-- The weighted integrands `A (log x)^m x^{-σ-1}` are integrable for `σ > c`. -/
lemma integrableOn_log_pow {A : ℝ → ℝ} (hAm : Measurable A) (hA : ∀ x, 1 < x → 0 ≤ A x) {c : ℝ}
    (hint : ∀ σ : ℝ, c < σ → IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1))
    {σ : ℝ} (hσ : c < σ) (m : ℕ) :
    IntegrableOn (fun x : ℝ => A x * Real.log x ^ m * x ^ (-σ - 1)) (Ioi 1) := by
  set η : ℝ := (σ - c) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set e : ℝ := η / (m + 1) with he
  have he0 : 0 < e := by rw [he]; positivity
  have hem : e * m ≤ η := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hσ' : c < σ - η := by rw [hη]; linarith
  have hg := (hint (σ - η) hσ').const_mul ((1 / e) ^ m)
  refine hg.mono' ((hAm.mul (Real.measurable_log.pow_const m)).mul
    (measurable_id.pow_const _)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun x hx => ?_)
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hAx := hA x hx1
  have hpow : Real.log x ^ m ≤ (1 / e) ^ m * x ^ η := by
    have h1 : Real.log x ≤ x ^ e / e := Real.log_le_rpow_div hx0.le he0
    have h2 : Real.log x ^ m ≤ (x ^ e / e) ^ m := pow_le_pow_left₀ hlog h1 m
    have h3 : (x ^ e / e) ^ m = (1 / e) ^ m * x ^ (e * m) := by
      rw [div_pow, Real.rpow_mul hx0.le, Real.rpow_natCast]; ring
    have h4 : x ^ (e * m) ≤ x ^ η := Real.rpow_le_rpow_of_exponent_le hx1.le hem
    calc Real.log x ^ m ≤ (x ^ e / e) ^ m := h2
      _ = (1 / e) ^ m * x ^ (e * m) := h3
      _ ≤ (1 / e) ^ m * x ^ η := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hsplit : x ^ (-(σ - η) - 1) = x ^ η * x ^ (-σ - 1) := by
    rw [← Real.rpow_add hx0]; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsplit]
  calc A x * Real.log x ^ m * x ^ (-σ - 1)
      ≤ A x * ((1 / e) ^ m * x ^ η) * x ^ (-σ - 1) := by gcongr
    _ = (1 / e) ^ m * (A x * (x ^ η * x ^ (-σ - 1))) := by ring

/-- **Differentiation under the integral.** On `Re z > c`, `(mellinK A k)' = mellinK A (k+1)`. -/
theorem hasDerivAt_mellinK {A : ℝ → ℝ} (hAm : Measurable A) (hA : ∀ x, 1 < x → 0 ≤ A x) {c : ℝ}
    (hint : ∀ σ : ℝ, c < σ → IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1))
    (k : ℕ) {z : ℂ} (hz : c < z.re) :
    HasDerivAt (mellinK A k) (mellinK A (k + 1) z) z := by
  set δ : ℝ := (z.re - c) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hcδ : c < z.re - δ := by rw [hδ]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1 : ℝ)))
    (x₀ := z) (s := Metric.ball z δ)
    (F := fun w x => (A x : ℂ) * (-(Real.log x : ℂ)) ^ k * (x : ℂ) ^ (-w - 1))
    (F' := fun w x => (A x : ℂ) * (-(Real.log x : ℂ)) ^ (k + 1) * (x : ℂ) ^ (-w - 1))
    (bound := fun x => A x * Real.log x ^ (k + 1) * x ^ (-(z.re - δ) - 1))
    (Metric.ball_mem_nhds z hδ0)
    (Eventually.of_forall (fun w => (measurable_mellinK_integrand hAm k w).aestronglyMeasurable))
    ?_ (measurable_mellinK_integrand hAm (k + 1) z).aestronglyMeasurable ?_
    (integrableOn_log_pow hAm hA hint hcδ (k + 1)) ?_
  · exact key.2
  · refine (integrableOn_log_pow hAm hA hint hz k).mono'
      (measurable_mellinK_integrand hAm k z).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun x hx => (norm_mellinK_integrand hA k z hx).le)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun x hx w hw => ?_)
    have hx1 : 1 < x := hx
    rw [norm_mellinK_integrand hA (k + 1) w hx1]
    have hw : z.re - δ ≤ w.re := by
      have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 : ‖w - z‖ < δ := by rw [← dist_eq_norm]; exact hw
      linarith [abs_le.mp h1]
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have := Real.rpow_le_rpow_of_exponent_le hx1.le (show -w.re - 1 ≤ -(z.re - δ) - 1 by linarith)
    have hAx := hA x hx1
    show A x * Real.log x ^ (k + 1) * x ^ (-w.re - 1) ≤
      A x * Real.log x ^ (k + 1) * x ^ (-(z.re - δ) - 1)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun x hx w _ => ?_)
    have hx0 : (x : ℂ) ≠ 0 := by
      have : (0 : ℝ) < x := zero_lt_one.trans hx
      exact_mod_cast this.ne'
    have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) w := by
      simpa using ((hasDerivAt_id w).neg.sub_const 1)
    have h2 := (h1.const_cpow (c := (x : ℂ)) (Or.inl hx0)).const_mul
      ((A x : ℂ) * (-(Real.log x : ℂ)) ^ k)
    convert h2 using 1
    show (A x : ℂ) * (-(Real.log x : ℂ)) ^ (k + 1) * (x : ℂ) ^ (-w - 1) = _
    rw [← Complex.ofReal_log (zero_lt_one.trans (show (1 : ℝ) < x from hx)).le]; ring

/-- The Mellin integral is holomorphic on its half-plane of convergence. -/
theorem differentiableOn_mellinOne {A : ℝ → ℝ} (hAm : Measurable A) (hA : ∀ x, 1 < x → 0 ≤ A x)
    {c : ℝ} (hint : ∀ σ : ℝ, c < σ → IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1)) :
    DifferentiableOn ℂ (mellinOne A) {z : ℂ | c < z.re} := by
  rw [mellinOne_eq_mellinK]
  intro z hz
  exact (hasDerivAt_mellinK hAm hA hint 0 hz).differentiableAt.differentiableWithinAt

/-- On the half-plane of convergence the `k`-th derivative is the `(-log x)^k`-weighted integral. -/
theorem iteratedDeriv_mellinOne {A : ℝ → ℝ} (hAm : Measurable A) (hA : ∀ x, 1 < x → 0 ≤ A x)
    {c : ℝ} (hint : ∀ σ : ℝ, c < σ → IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1))
    (k : ℕ) : EqOn (iteratedDeriv k (mellinOne A)) (mellinK A k) {z : ℂ | c < z.re} := by
  have hU : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const Complex.continuous_re
  induction k with
  | zero => intro z _; simp [mellinOne_eq_mellinK]
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (mellinOne A) =ᶠ[𝓝 z] mellinK A k :=
      Filter.eventually_of_mem (hU.mem_nhds hz) ih
    rw [hev.deriv_eq]
    exact (hasDerivAt_mellinK hAm hA hint k hz).deriv

/-- On the real axis the weighted integrals are real: `mellinK A k σ = (-1)^k ∫ A (log x)^k x^{-σ-1}`. -/
lemma mellinK_ofReal (A : ℝ → ℝ) (k : ℕ) (σ : ℝ) :
    mellinK A k (σ : ℂ) =
      (-1) ^ k * ((∫ x in Ioi (1 : ℝ), A x * Real.log x ^ k * x ^ (-σ - 1) : ℝ) : ℂ) := by
  unfold mellinK
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := (zero_lt_one.trans (show (1 : ℝ) < x from hx)).le
  have hc : (x : ℂ) ^ (-(σ : ℂ) - 1) = ((x ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx0]; push_cast; ring_nf
  rw [hc, neg_pow]
  push_cast
  ring

/-- **Landau's theorem.** For `A ≥ 0`, if the Mellin integral converges for `Re z > c` and agrees
there with a function holomorphic on a disc around the real point `c`, then it converges somewhere
left of `c`. -/
theorem landau_mellin {A : ℝ → ℝ} (hAm : Measurable A) (hA : ∀ x, 1 < x → 0 ≤ A x) {c r : ℝ}
    (hr : 0 < r)
    (hint : ∀ σ : ℝ, c < σ → IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1))
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) r))
    (hGeq : ∀ z ∈ Metric.ball (c : ℂ) r, c < z.re → G z = mellinOne A z) :
    ∃ σ < c, IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1) := by
  set σ₁ : ℝ := c + r / 4 with hσ₁
  set η : ℝ := r / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hcσ₁ : c < σ₁ := by rw [hσ₁]; linarith
  -- the holomorphic extension, Taylor-expanded at `σ₁`
  have hsub : Metric.ball (σ₁ : ℂ) (3 * r / 4) ⊆ Metric.ball (c : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hd : dist (σ₁ : ℂ) (c : ℂ) = r / 4 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hσ₁,
        add_sub_cancel_left, abs_of_pos (by linarith)]
    calc dist z c ≤ dist z σ₁ + dist (σ₁ : ℂ) (c : ℂ) := dist_triangle _ _ _
      _ < 3 * r / 4 + r / 4 := by rw [hd]; linarith
      _ = r := by ring
  have hzmem : ((σ₁ - η : ℝ) : ℂ) ∈ Metric.ball (σ₁ : ℂ) (3 * r / 4) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show σ₁ - η - σ₁ = -η by ring, abs_neg, abs_of_pos hη0, hη]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball (hG.mono hsub) hzmem
  -- its Taylor coefficients at `σ₁` are those of the Mellin integral
  set U : Set ℂ := Metric.ball (c : ℂ) r ∩ {z : ℂ | c < z.re} with hU
  have hUo : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hEq : EqOn G (mellinOne A) U := fun z hz => hGeq z hz.1 hz.2
  have hσ₁U : (σ₁ : ℂ) ∈ U := by
    refine ⟨?_, by simpa using hcσ₁⟩
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, hσ₁, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  set J : ℕ → ℝ := fun k => ∫ x in Ioi (1 : ℝ), A x * Real.log x ^ k * x ^ (-σ₁ - 1) with hJ
  have hder : ∀ k, iteratedDeriv k G σ₁ = (-1) ^ k * (J k : ℂ) := by
    intro k
    rw [hEq.iteratedDeriv_of_isOpen hUo k hσ₁U,
      iteratedDeriv_mellinOne hAm hA hint k (show c < (σ₁ : ℂ).re by simpa using hcσ₁),
      mellinK_ofReal]
  have hsign : ∀ k : ℕ, ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by
    intro k; rw [← mul_pow]; norm_num
  have hterm : ∀ k : ℕ, ((k.factorial : ℂ))⁻¹ • ((((σ₁ - η : ℝ) : ℂ) - σ₁) ^ k •
      iteratedDeriv k G σ₁) = ((η ^ k / k.factorial * J k : ℝ) : ℂ) := by
    intro k
    rw [smul_eq_mul, smul_eq_mul, hder k,
      show ((σ₁ - η : ℝ) : ℂ) - σ₁ = -(η : ℂ) by push_cast; ring, neg_pow]
    push_cast
    calc ((k.factorial : ℂ))⁻¹ * ((-1) ^ k * (η : ℂ) ^ k * ((-1) ^ k * (J k : ℂ)))
        = ((k.factorial : ℂ))⁻¹ * (η : ℂ) ^ k * (J k : ℂ) * ((-1) ^ k * (-1) ^ k) := by ring
      _ = (η : ℂ) ^ k / (k.factorial : ℂ) * (J k : ℂ) := by rw [hsign]; ring
  simp_rw [hterm] at hT
  have hsum : Summable (fun k : ℕ => η ^ k / k.factorial * J k) :=
    Complex.summable_ofReal.mp hT.summable
  -- monotone convergence: `∫ A x^{-(σ₁-η)-1} = Σ_k η^k/k! · J k < ∞`
  refine ⟨σ₁ - η, by rw [hσ₁, hη]; linarith, ?_⟩
  have hJnn : ∀ k, 0 ≤ J k := fun k => setIntegral_nonneg measurableSet_Ioi (fun x hx => by
    have hx1 : (1 : ℝ) < x := hx
    have := hA x hx1
    have := Real.log_nonneg hx1.le
    positivity)
  set f : ℕ → ℝ → ℝ := fun k x => η ^ k / k.factorial * (A x * Real.log x ^ k * x ^ (-σ₁ - 1))
    with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    ((hAm.mul (Real.measurable_log.pow_const k)).mul (measurable_id.pow_const _)).const_mul _
  have hfnn : ∀ k, ∀ x ∈ Ioi (1 : ℝ), 0 ≤ f k x := fun k x hx => by
    have hx1 : (1 : ℝ) < x := hx
    have := hA x hx1
    have := Real.log_nonneg hx1.le
    simp only [hf]; positivity
  have hfint : ∀ k, IntegrableOn (f k) (Ioi 1) := fun k =>
    (integrableOn_log_pow hAm hA hint hcσ₁ k).const_mul _
  have hfI : ∀ k, ∫ x in Ioi (1 : ℝ), f k x = η ^ k / k.factorial * J k := fun k => by
    simp only [hf, hJ]; rw [integral_const_mul]
  have hps : ∀ x ∈ Ioi (1 : ℝ), HasSum (fun k => f k x) (A x * x ^ (-(σ₁ - η) - 1)) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have he : HasSum (fun k : ℕ => (η * Real.log x) ^ k / k.factorial)
        (Real.exp (η * Real.log x)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    have he2 := he.mul_left (A x * x ^ (-σ₁ - 1))
    have hval : A x * x ^ (-σ₁ - 1) * Real.exp (η * Real.log x) = A x * x ^ (-(σ₁ - η) - 1) := by
      rw [show -(σ₁ - η) - 1 = (-σ₁ - 1) + η by ring, Real.rpow_add hx0,
        Real.rpow_def_of_pos hx0 η, mul_comm (Real.log x) η]
      ring
    rw [hval] at he2
    convert he2 using 1
    funext k
    simp only [hf]
    rw [mul_pow]; ring
  have hfin : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (A x * x ^ (-(σ₁ - η) - 1)) < ⊤ := by
    calc ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (A x * x ^ (-(σ₁ - η) - 1))
        = ∫⁻ x in Ioi (1 : ℝ), ∑' k, ENNReal.ofReal (f k x) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
          rw [← (hps x hx).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => hfnn k x hx)
            (hps x hx).summable]
      _ = ∑' k, ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (f k x) :=
          lintegral_tsum (fun k => (hfm k).ennreal_ofReal.aemeasurable)
      _ = ∑' k, ENNReal.ofReal (∫ x in Ioi (1 : ℝ), f k x) := by
          congr 1; funext k
          rw [ofReal_integral_eq_lintegral_ofReal (hfint k)]
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
          exact Eventually.of_forall (fun x hx => hfnn k x hx)
      _ = ENNReal.ofReal (∑' k, ∫ x in Ioi (1 : ℝ), f k x) := by
          rw [ENNReal.ofReal_tsum_of_nonneg]
          · intro k; rw [hfI k]; have := hJnn k; positivity
          · simp_rw [hfI]; exact hsum
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hgm : Measurable (fun x : ℝ => A x * x ^ (-(σ₁ - η) - 1)) :=
    hAm.mul (measurable_id.pow_const _)
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact hfin
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun x hx => by
      have hx1 : (1 : ℝ) < x := hx
      have := hA x hx1
      positivity)

end Generations
