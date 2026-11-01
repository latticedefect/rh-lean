import Mathlib
open Complex Filter Topology MeasureTheory

noncomputable def Phi (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

theorem poly_le_exp_two_mul (t L : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, t * u ^ 2 + L * u ≤ Real.pi * Real.exp (2 * u) := by
  have h2 : (fun x : ℝ => x ^ 2) =o[Filter.atTop] fun x => Real.exp (2 * x) :=
    isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ) < 2)
  have hεpos : (0:ℝ) < Real.pi / (2 * (|t| + 2)) := by positivity
  have hev := Asymptotics.isLittleO_iff.mp h2 hεpos
  filter_upwards [hev, Filter.eventually_ge_atTop (max 3 |L|)] with u hu huL
  have hu3 : (3:ℝ) ≤ u := le_trans (le_max_left _ _) huL
  have huL' : |L| ≤ u := le_trans (le_max_right _ _) huL
  have hu2' : u ^ 2 ≤ (Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u) := by
    have habs : ‖(u:ℝ) ^ 2‖ ≤ (Real.pi / (2 * (|t| + 2))) * ‖Real.exp (2 * u)‖ := hu
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (Real.exp_pos (2 * u))] at habs
  have hpos : (0:ℝ) < 2 * (|t| + 2) := by positivity
  have key : (2 * (|t| + 2)) * u ^ 2 ≤ Real.pi * Real.exp (2 * u) := by
    have hmul := mul_le_mul_of_nonneg_left hu2' hpos.le
    have hRHS : (2 * (|t| + 2)) * ((Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u))
        = Real.pi * Real.exp (2 * u) := by
      field_simp
    rwa [hRHS] at hmul
  have hLu : L * u ≤ u ^ 2 := by nlinarith [le_abs_self L, huL', sq_nonneg u]
  have htu : t * u ^ 2 ≤ |t| * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg u)
  nlinarith [key, hLu, htu, sq_nonneg u, abs_nonneg t]

/-- `exp (A u² + L u - π e^{2u})` is integrable on `(0, ∞)`. -/
theorem integrableOn_gauss_dexp (A L : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (A * u ^ 2 + L * u - Real.pi * Real.exp (2 * u))) (Set.Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos (by fun_prop) ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [poly_le_exp_two_mul A (L + 1)] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), one_mul]
  apply Real.exp_le_exp.mpr
  linarith

/-- the bound on `Φ` for `u ≥ 0`. -/
theorem Phi_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
    |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := by
  set c : ℕ → ℝ := fun n => Real.exp Real.pi * (2 * Real.pi ^ 2 * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * n))
      + 3 * Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n))) with hc
  have hcs : Summable c := by
    have h4 := Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 Real.pi_pos
    exact ((h4.mul_left (2 * Real.pi ^ 2)).add (h2.mul_left (3 * Real.pi))).mul_left (Real.exp Real.pi)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    simp only [hc]; positivity
  refine ⟨∑' n, c n, tsum_nonneg hc0, fun u hu => ?_⟩
  have hsum : HasSum (fun n => c n * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
      ((∑' n, c n) * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) :=
    hcs.hasSum.mul_right _
  unfold Phi
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hsum (fun n => ?_)
  rw [Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hc]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hexp : Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) ≤
      Real.exp Real.pi * Real.exp (-Real.pi * n) * Real.exp (-(Real.pi * Real.exp (2 * u))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ((n : ℝ) ^ 2 - 1) * 1 ≤ ((n : ℝ) ^ 2 - 1) * Real.exp (2 * u) :=
      mul_le_mul_of_nonneg_left hE (by nlinarith)
    have : (n : ℝ) ^ 2 * Real.exp (2 * u) ≥ Real.exp (2 * u) + (n - 1) := by nlinarith
    nlinarith [Real.pi_pos]
  have e1 : Real.exp (5 * u / 2) ≤ Real.exp (9 * u / 2) := Real.exp_le_exp.mpr (by linarith)
  have hn2 : (0:ℝ) ≤ (n:ℝ) ^ 2 := by positivity
  have hn4 : (0:ℝ) ≤ (n:ℝ) ^ 4 := by positivity
  have hA : |2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)| ≤
      (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 * u / 2) := by
    rw [abs_le]
    have := Real.pi_pos
    have hb : 0 ≤ 3 * Real.pi * (n : ℝ) ^ 2 := by positivity
    have ha : 0 ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 := by positivity
    have m1 := mul_nonneg hb (sub_nonneg.mpr e1)
    have m2 := mul_nonneg ha (Real.exp_pos (9 * u / 2)).le
    have m3 := mul_nonneg hb (Real.exp_pos (5 * u / 2)).le
    have m4 := mul_nonneg hb (Real.exp_pos (9 * u / 2)).le
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp := Real.pi_pos
  calc _ ≤ ((2 * Real.pi ^ 2 * (n : ℝ) ^ 4 + 3 * Real.pi * (n : ℝ) ^ 2) * Real.exp (9 * u / 2)) *
        (Real.exp Real.pi * Real.exp (-Real.pi * n) * Real.exp (-(Real.pi * Real.exp (2 * u)))) := by
        apply mul_le_mul hA hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by
        simp only [hc, sub_eq_add_neg, Real.exp_add]
        ring

theorem norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := neg_abs_le w.im
    linarith
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := le_abs_self w.im
    linarith
  calc ‖(Complex.exp (w * I) + Complex.exp (-w * I)) / 2‖ = ‖Complex.exp (w * I) + Complex.exp (-w * I)‖ / 2 := by simp
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := le_abs_self w.im
    linarith
  have h2 : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    have := Complex.abs_im_le_norm w
    have := neg_abs_le w.im
    linarith
  calc ‖(Complex.exp (-w * I) - Complex.exp (w * I)) * I / 2‖
      = ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ / 2 := by simp
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-- the integrand of `H`. -/
noncomputable def Fi (p : ℝ × ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (p.1 * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (p.2 * u)

theorem Phi_measurable : Measurable Phi := by
  unfold Phi
  exact Measurable.tsum (fun n => by fun_prop)

theorem Fi_meas (p : ℝ × ℂ) : AEStronglyMeasurable (Fi p) (volume.restrict (Set.Ioi (0:ℝ))) := by
  unfold Fi
  have := Phi_measurable
  exact (by fun_prop : Measurable fun u : ℝ => ((Real.exp (p.1 * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (p.2 * u)).aestronglyMeasurable

/-- the majorant. -/
theorem Fi_bound {C : ℝ} (hC : ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
    {T R : ℝ} {p : ℝ × ℂ} (hT : p.1 ≤ T) (hR : ‖p.2‖ ≤ R) {u : ℝ} (hu : 0 < u) :
    ‖Fi p u‖ ≤ C * Real.exp (T * u ^ 2 + (9 / 2 + R) * u - Real.pi * Real.exp (2 * u)) := by
  unfold Fi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (p.1 * u ^ 2) ≤ Real.exp (T * u ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (sq_nonneg u))
  have h2 : ‖Complex.cos (p.2 * u)‖ ≤ Real.exp (R * u) := by
    refine (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right hR hu.le
  have h3 := hC u hu.le
  have hC0 : 0 ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := (abs_nonneg _).trans h3
  calc Real.exp (p.1 * u ^ 2) * |Phi u| * ‖Complex.cos (p.2 * u)‖
      ≤ Real.exp (T * u ^ 2) * (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) * Real.exp (R * u) := by
        gcongr
    _ = _ := by
        rw [mul_comm (Real.exp (T * u ^ 2)), mul_assoc, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

theorem H_jointContinuous' : Continuous (fun p : ℝ × ℂ => ∫ u in Set.Ioi (0:ℝ), Fi p u) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  rw [continuous_iff_continuousAt]
  intro p0
  refine continuousAt_of_dominated (bound := fun u => C * Real.exp ((|p0.1| + 1) * u ^ 2 +
      (9 / 2 + (‖p0.2‖ + 1)) * u - Real.pi * Real.exp (2 * u))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall Fi_meas
  · have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 p0, p.1 ≤ |p0.1| + 1 ∧ ‖p.2‖ ≤ ‖p0.2‖ + 1 := by
      have a1 : ∀ᶠ p : ℝ × ℂ in 𝓝 p0, |p.1 - p0.1| < 1 :=
        (continuous_fst.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const (by simp)
      have a2 : ∀ᶠ p : ℝ × ℂ in 𝓝 p0, ‖p.2 - p0.2‖ < 1 :=
        (continuous_snd.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [a1, a2] with p h1 h2
      refine ⟨?_, ?_⟩
      · have := abs_lt.mp h1; have := le_abs_self p0.1; linarith
      · have := norm_le_norm_add_norm_sub' p.2 p0.2; linarith
    filter_upwards [h1] with p hp
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u hu => Fi_bound hC hp.1 hp.2 hu
  · exact (integrableOn_gauss_dexp _ _).const_mul C
  · refine Eventually.of_forall fun u => ?_
    unfold Fi
    exact (by fun_prop : Continuous fun p : ℝ × ℂ => ((Real.exp (p.1 * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (p.2 * u)).continuousAt

/-- the `z`-derivative of the integrand. -/
noncomputable def Fi' (t : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-(Complex.sin (z * u)) * u)

theorem Fi'_bound {C : ℝ} (hC : ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
    {t R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) {u : ℝ} (hu : 0 < u) :
    ‖Fi' t z u‖ ≤ C * Real.exp (t * u ^ 2 + (9 / 2 + (R + 1)) * u - Real.pi * Real.exp (2 * u)) := by
  unfold Fi'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), norm_mul,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have h2 : ‖Complex.sin (z * u)‖ ≤ Real.exp (R * u) := by
    refine (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right hR hu.le
  have h4 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h3 := hC u hu.le
  have hC0 : 0 ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := (abs_nonneg _).trans h3
  calc Real.exp (t * u ^ 2) * |Phi u| * (‖Complex.sin (z * u)‖ * u)
      ≤ Real.exp (t * u ^ 2) * (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) *
          (Real.exp (R * u) * Real.exp u) := by
        gcongr
    _ = _ := by
        rw [mul_comm (Real.exp (t * u ^ 2)), mul_assoc, mul_assoc C, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        congr 2; ring

theorem H_differentiable' (t : ℝ) : Differentiable ℂ (fun z : ℂ => ∫ u in Set.Ioi (0:ℝ), Fi (t, z) u) := by
  intro z0
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  have hint : ∀ z : ℂ, Integrable (Fi (t, z)) (volume.restrict (Set.Ioi (0:ℝ))) := by
    intro z
    refine Integrable.mono' ((integrableOn_gauss_dexp t (9 / 2 + ‖z‖)).const_mul C) (Fi_meas _) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u hu => Fi_bound hC (le_refl t) (le_refl ‖z‖) hu
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Set.Ioi (0:ℝ))) (s := Metric.ball z0 1) (x₀ := z0)
    (F := fun z u => Fi (t, z) u) (F' := fun z u => Fi' t z u)
    (bound := fun u => C * Real.exp (t * u ^ 2 + (9 / 2 + ((‖z0‖ + 1) + 1)) * u - Real.pi * Real.exp (2 * u)))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun z => Fi_meas _) (hint z0)
    (by
      unfold Fi'
      have := Phi_measurable
      exact (by fun_prop : Measurable fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-(Complex.sin (z0 * u)) * u)).aestronglyMeasurable)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x hx => Fi'_bound hC ?_ hu
      have := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' x z0
      linarith [Metric.mem_ball.mp hx, dist_eq_norm x z0])
    ((integrableOn_gauss_dexp _ _).const_mul C)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x _ => ?_
      unfold Fi Fi'
      have h1 : HasDerivAt (fun z : ℂ => z * (u : ℂ)) (u : ℂ) x := by
        simpa using (hasDerivAt_id x).mul_const (u : ℂ)
      have h2 := (Complex.hasDerivAt_cos (x * u)).comp x h1
      have h3 := h2.const_mul (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ))
      exact h3)
  exact key.2.differentiableAt
