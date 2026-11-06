
/-- **RH from the heat flow, end to end.**  If `H t` is real-rooted at times `t ≥ 0` arbitrarily close to `0` (de Bruijn–Newman
`Λ ≤ 0`), Mathlib's `RiemannHypothesis` holds.  Pólya's `H_zero` is proved, so this hypothesis is the only one left
(the proof of Door 3's `door3_deBruijnNewman`, with its open input `realRooted_near_zero` made a hypothesis). -/
theorem rh_of_realRooted_near_zero (h : ∀ ε > 0, ∃ t : ℝ, 0 ≤ t ∧ t < ε ∧ RealRooted t) :
    _root_.RiemannHypothesis := by
  choose t ht0 htε hrr using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  refine rh_of_realRooted_times (t := t) ?_ hrr
  refine squeeze_zero ht0 (fun k => (htε k).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## Bridges (new): `xiLine` and the sealed `ξ`; the moments of `Φ` -/

section Bridges

open MeasureTheory

/-- **`Ξ` is the sealed `ξ` on the critical line**: `Ξ(z) = ξ(1/2 + i z)`, `ξ = RH.Thesis.Xi.xi` (frozen, unit 11). -/
theorem xiLine_eq_xi (z : ℂ) : xiLine z = xi (1 / 2 + I * z) := by
  unfold xiLine
  rw [mul_comm z I]

/-- **`Ξ` and Mathlib's completed zeta**: off `z = ±i/2`, `Ξ(z) = -(z² + 1/4)/2 · Λ(1/2 + i z)`, `Λ = completedRiemannZeta`
(the sealed `xi_eq_completed`). -/
theorem xiLine_eq_completed (z : ℂ) (hz : z ^ 2 + 1 / 4 ≠ 0) :
    xiLine z = -(z ^ 2 + 1 / 4) / 2 * completedRiemannZeta (1 / 2 + I * z) := by
  have hprod : (1 / 2 + I * z) * (1 / 2 + I * z - 1) = -(z ^ 2 + 1 / 4) := by
    linear_combination z ^ 2 * Complex.I_sq
  have h0 : (1 / 2 + I * z) ≠ 0 := by
    intro h0; apply hz; rw [← neg_eq_zero, ← hprod, h0, zero_mul]
  have h1 : (1 / 2 + I * z) ≠ 1 := by
    intro h1; apply hz; rw [← neg_eq_zero, ← hprod, h1, sub_self, mul_zero]
  rw [xiLine_eq_xi, RH.Thesis.Xi.xi_eq_completed h0 h1, hprod]

/-- **`Ξ` is even**: `Ξ(-z) = Ξ(z)`, the sealed reflection `ξ(1 - s) = ξ(s)` read on the critical line. -/
theorem xiLine_neg (z : ℂ) : xiLine (-z) = xiLine z := by
  unfold xiLine
  rw [← RH.Thesis.Reflection.xi_one_sub (1 / 2 + z * I)]
  congr 1
  ring

/-- The `k`-th derivative of `cos`: `cosD k w = (i^k e^{iw} + (-i)^k e^{-iw})/2`. -/
noncomputable def cosD (k : ℕ) (w : ℂ) : ℂ :=
  (I ^ k * Complex.exp (w * I) + (-I) ^ k * Complex.exp (-w * I)) / 2

theorem cosD_zero (w : ℂ) : cosD 0 w = Complex.cos w := by
  simp [cosD, Complex.cos]

theorem hasDerivAt_cosD (k : ℕ) (w : ℂ) : HasDerivAt (cosD k) (cosD (k + 1) w) w := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (w * I)) (Complex.exp (w * I) * I) w :=
    ((hasDerivAt_id w).mul_const I).cexp.congr_deriv (by simp)
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * I)) (Complex.exp (-w * I) * (-I)) w :=
    (((hasDerivAt_id w).neg).mul_const I).cexp.congr_deriv (by simp)
  have h := ((h1.const_mul (I ^ k)).add (h2.const_mul ((-I) ^ k))).div_const 2
  refine h.congr_deriv ?_
  simp only [cosD, pow_succ]
  ring

theorem cosD_zero_even (n : ℕ) : cosD (2 * n) 0 = (-1) ^ n := by
  simp only [cosD, zero_mul, neg_zero, Complex.exp_zero, mul_one, pow_mul, Complex.I_sq, neg_sq]
  ring

theorem cosD_zero_odd (n : ℕ) : cosD (2 * n + 1) 0 = 0 := by
  simp only [cosD, zero_mul, neg_zero, Complex.exp_zero, mul_one, pow_succ, pow_mul]
  ring

theorem norm_cosD_le (k : ℕ) (w : ℂ) : ‖cosD k w‖ ≤ Real.exp ‖w‖ := by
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
  have hI : ∀ m : ℕ, ‖I ^ m‖ = 1 := fun m => by rw [norm_pow, Complex.norm_I, one_pow]
  have hnI : ∀ m : ℕ, ‖(-I) ^ m‖ = 1 := fun m => by rw [norm_pow, norm_neg, Complex.norm_I, one_pow]
  unfold cosD
  calc ‖(I ^ k * Complex.exp (w * I) + (-I) ^ k * Complex.exp (-w * I)) / 2‖
      = ‖I ^ k * Complex.exp (w * I) + (-I) ^ k * Complex.exp (-w * I)‖ / 2 := by simp
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hI, one_mul]; exact h1
        · rw [norm_mul, hnI, one_mul]; exact h2
    _ = _ := by ring

/-- The integrand of the `k`-th `z`-derivative of `H 0`. -/
noncomputable def momentIntegrand (k : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  ((Phi u * u ^ k : ℝ) : ℂ) * cosD k (z * u)

theorem momentIntegrand_meas (k : ℕ) (z : ℂ) :
    AEStronglyMeasurable (momentIntegrand k z) (volume.restrict (Set.Ioi (0:ℝ))) := by
  have := Phi_measurable
  have hc : Continuous (fun u : ℝ => cosD k (z * u)) := by unfold cosD; fun_prop
  unfold momentIntegrand
  exact ((by fun_prop : Measurable fun u : ℝ => ((Phi u * u ^ k : ℝ) : ℂ)).mul hc.measurable).aestronglyMeasurable

theorem momentIntegrand_bound {C : ℝ}
    (hC : ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)))
    (k : ℕ) {R : ℝ} {z : ℂ} (hR : ‖z‖ ≤ R) {u : ℝ} (hu : 0 < u) :
    ‖momentIntegrand k z u‖ ≤
      C * k.factorial * Real.exp (0 * u ^ 2 + (9 / 2 + (R + 1)) * u - Real.pi * Real.exp (2 * u)) := by
  unfold momentIntegrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.le k)]
  have h2 : ‖cosD k (z * u)‖ ≤ Real.exp (R * u) := by
    refine (norm_cosD_le _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right hR hu.le
  have h4 : u ^ k ≤ k.factorial * Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu.le k
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at this
    linarith
  have h3 := hC u hu.le
  have hC0 : 0 ≤ C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) := (abs_nonneg _).trans h3
  calc |Phi u| * u ^ k * ‖cosD k (z * u)‖
      ≤ (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) * (k.factorial * Real.exp u) *
          Real.exp (R * u) := by
        gcongr
    _ = _ := by
        rw [show C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) * (k.factorial * Real.exp u) *
            Real.exp (R * u) = C * k.factorial * (Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) *
              Real.exp u * Real.exp (R * u)) by ring, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

theorem integrable_momentIntegrand (k : ℕ) (z : ℂ) :
    Integrable (momentIntegrand k z) (volume.restrict (Set.Ioi (0:ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  refine Integrable.mono' ((integrableOn_gauss_dexp 0 (9 / 2 + (‖z‖ + 1))).const_mul (C * k.factorial))
    (momentIntegrand_meas _ _) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  exact momentIntegrand_bound hC k (le_refl _) hu

/-- `z ↦ ∫_{u>0} Φ(u) u^k cos^{(k)}(z u) du` has derivative the same integral at `k + 1`. -/
theorem hasDerivAt_moment (k : ℕ) (z0 : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ u in Set.Ioi (0:ℝ), momentIntegrand k z u)
      (∫ u in Set.Ioi (0:ℝ), momentIntegrand (k + 1) z0 u) z0 := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume.restrict (Set.Ioi (0:ℝ))) (s := Metric.ball z0 1) (x₀ := z0)
    (F := fun z u => momentIntegrand k z u) (F' := fun z u => momentIntegrand (k + 1) z u)
    (bound := fun u => C * (k + 1).factorial *
      Real.exp (0 * u ^ 2 + (9 / 2 + ((‖z0‖ + 1) + 1)) * u - Real.pi * Real.exp (2 * u)))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun z => momentIntegrand_meas _ _)
    (integrable_momentIntegrand k z0) (momentIntegrand_meas _ _)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x hx => momentIntegrand_bound hC (k + 1) ?_ hu
      have := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' x z0
      linarith)
    ((integrableOn_gauss_dexp _ _).const_mul _)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu x _ => ?_
      unfold momentIntegrand
      have h1 : HasDerivAt (fun z : ℂ => z * (u : ℂ)) (u : ℂ) x := by
        simpa using (hasDerivAt_id x).mul_const (u : ℂ)
      have h2 := ((hasDerivAt_cosD k (x * u)).comp x h1).const_mul ((Phi u * u ^ k : ℝ) : ℂ)
      refine h2.congr_deriv ?_
      push_cast
      ring)
  exact key.2

/-- The `k`-th derivative of `Ξ` is `4 ∫_{u>0} Φ(u) u^k cos^{(k)}(z u) du` (from `H_zero`). -/
theorem iteratedDeriv_xiLine (k : ℕ) :
    iteratedDeriv k xiLine = fun z => 4 * ∫ u in Set.Ioi (0:ℝ), momentIntegrand k z u := by
  induction k with
  | zero =>
    funext z
    rw [iteratedDeriv_zero]
    have h := H_zero z
    have hH : H 0 z = ∫ u in Set.Ioi (0:ℝ), momentIntegrand 0 z u := by
      unfold H
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [momentIntegrand, cosD_zero]
    rw [← hH, h]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    exact ((hasDerivAt_moment k z).const_mul 4).deriv

/-- **The moment identity (route 1's start)**: the even Taylor coefficients of `Ξ` at `0` are the moments of Pólya's kernel,
`Ξ^{(2n)}(0) = 4 (-1)^n ∫_0^∞ u^{2n} Φ(u) du`. -/
theorem iteratedDeriv_xiLine_even (n : ℕ) :
    iteratedDeriv (2 * n) xiLine 0 =
      4 * (-1) ^ n * ((∫ u in Set.Ioi (0:ℝ), u ^ (2 * n) * Phi u : ℝ) : ℂ) := by
  rw [iteratedDeriv_xiLine]
  simp only [momentIntegrand, zero_mul, cosD_zero_even]
  rw [integral_mul_const, ← integral_complex_ofReal]
  have : (fun u : ℝ => ((Phi u * u ^ (2 * n) : ℝ) : ℂ)) = fun u : ℝ => ((u ^ (2 * n) * Phi u : ℝ) : ℂ) := by
    funext u; rw [mul_comm]
  rw [this]
  ring

/-- **The odd Taylor coefficients of `Ξ` at `0` vanish**: `Ξ^{(2n+1)}(0) = 0`. -/
theorem iteratedDeriv_xiLine_odd (n : ℕ) : iteratedDeriv (2 * n + 1) xiLine 0 = 0 := by
  rw [iteratedDeriv_xiLine]
  simp only [momentIntegrand, zero_mul, cosD_zero_odd, mul_zero, integral_zero]

end Bridges

end RH.Door3
