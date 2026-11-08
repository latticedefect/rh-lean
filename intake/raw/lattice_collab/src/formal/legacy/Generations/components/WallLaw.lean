import Mathlib

/-!
# The lens wall, made exact (V65)

The Cesàro prime clock never crosses the lens (V21, V65), and V65 measured the cross-scale restoring force behind it
(the largest primes cancel lower-scale overshoot). Its limit object is the heading rate of the ξ-trail. Here:

* **Linear blindness** (`tendsto_mean_disjoint_scales`, `tendsto_mean_prime_scales`): two prime scales (disjoint sets of
  frequencies `log n`) have time-averaged product `→ 0`. The restoring force is invisible to every linear statistic; only
  a nonlinear one can carry it.
* `riemannXi s = s(s - 1)Λ₀(s) + 1`: entire, equal to `s(s - 1)Λ(s)` off `0, 1` (`riemannXi_eq`). (Λ itself has a pole at
  `1`, which makes `Re Λ'/Λ < 0` just right of `1`; a wall hypothesis on Λ would be vacuous, so the wall is stated on ξ.)
* `re_logDeriv_neg_left_of_zero`: just LEFT of any zero of finite order of an analytic function, `Re (f'/f) < 0`.
* **`riemannHypothesis_of_xi_wall`**: if `Re (ξ'/ξ) ≥ 0` at every non-zero point with `Re s > 1/2`, then RH.
* Boundary data of the wall:
  * `re_xi_logDeriv_crit`: `Re (ξ'/ξ) = 0` on the critical line (off the zeros);
  * `re_xi_logDeriv_pos_far_right`: for `1 < σ < 2`, `Re (ξ'/ξ)(σ + it) > 0` at all large heights (Euler product +
    lens bound).

What is NOT proved: the wall in the strip `1/2 < σ ≤ 1` (that is RH).
-/

open Complex Real Filter Topology

namespace Generations

/-! ### Linear blindness of disjoint scales -/

lemma wall_integral_cos {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.cos (c * t) = Real.sin (c * T) / c := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.sin (c * t) / c) (Real.cos (c * t)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul c).sin).div_const c
    convert h using 1
    simp only [id, mul_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => Real.cos (c * t)).intervalIntegrable _ _)]
  simp

lemma wall_abs_integral_cos_le {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    |∫ t in (0 : ℝ)..T, Real.cos (c * t)| ≤ 1 / |c| := by
  rw [wall_integral_cos hc, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg c)

lemma wall_cos_mul_cos (a b t : ℝ) :
    Real.cos (a * t) * Real.cos (b * t) = (Real.cos ((a - b) * t) + Real.cos ((a + b) * t)) / 2 := by
  have h1 := Real.cos_sub (a * t) (b * t)
  have h2 := Real.cos_add (a * t) (b * t)
  rw [show (a - b) * t = a * t - b * t by ring, show (a + b) * t = a * t + b * t by ring, h1, h2]
  ring

/-- Two pure tones of different frequencies are uncorrelated on average. -/
theorem tendsto_mean_cos_mul_cos {a b : ℝ} (h1 : a - b ≠ 0) (h2 : a + b ≠ 0) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, Real.cos (a * t) * Real.cos (b * t)) / T) atTop (𝓝 0) := by
  set K : ℝ := (1 / |a - b| + 1 / |a + b|) / 2 with hK
  have hbound : ∀ T : ℝ, |∫ t in (0 : ℝ)..T, Real.cos (a * t) * Real.cos (b * t)| ≤ K := by
    intro T
    have e : ∫ t in (0 : ℝ)..T, Real.cos (a * t) * Real.cos (b * t) =
        ((∫ t in (0 : ℝ)..T, Real.cos ((a - b) * t)) + ∫ t in (0 : ℝ)..T, Real.cos ((a + b) * t)) / 2 := by
      simp_rw [wall_cos_mul_cos a b]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ => Real.cos ((a - b) * t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.cos ((a + b) * t)).intervalIntegrable _ _)]
    rw [e, abs_div, abs_two]
    have := abs_add_le (∫ t in (0 : ℝ)..T, Real.cos ((a - b) * t)) (∫ t in (0 : ℝ)..T, Real.cos ((a + b) * t))
    have e1 := wall_abs_integral_cos_le h1 T
    have e2 := wall_abs_integral_cos_le h2 T
    rw [hK]
    linarith
  have hK0 : Tendsto (fun T : ℝ => K / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hK0
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right (hbound T) hT.le

/-- **Linear blindness.** Two finite cosine sums with disjoint frequency sets (no common frequency, no opposite pair) have
time-averaged product tending to `0`. -/
theorem tendsto_mean_disjoint_scales {ι κ : Type*} (S : Finset ι) (S' : Finset κ) (a lam : ι → ℝ) (b mu : κ → ℝ)
    (hsub : ∀ i ∈ S, ∀ j ∈ S', lam i - mu j ≠ 0) (hadd : ∀ i ∈ S, ∀ j ∈ S', lam i + mu j ≠ 0) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, (∑ i ∈ S, a i * Real.cos (lam i * t)) *
      (∑ j ∈ S', b j * Real.cos (mu j * t))) / T) atTop (𝓝 0) := by
  have e : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, (∑ i ∈ S, a i * Real.cos (lam i * t)) *
      (∑ j ∈ S', b j * Real.cos (mu j * t))) / T =
      ∑ i ∈ S, ∑ j ∈ S', a i * b j * ((∫ t in (0 : ℝ)..T, Real.cos (lam i * t) * Real.cos (mu j * t)) / T) := by
    intro T
    have hexp : (fun t : ℝ => (∑ i ∈ S, a i * Real.cos (lam i * t)) * (∑ j ∈ S', b j * Real.cos (mu j * t))) =
        fun t => ∑ i ∈ S, ∑ j ∈ S', a i * b j * (Real.cos (lam i * t) * Real.cos (mu j * t)) := by
      ext t; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
    rw [hexp, intervalIntegral.integral_finset_sum (fun i _ => ?_), Finset.sum_div]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [intervalIntegral.integral_finset_sum (fun j _ => ?_), Finset.sum_div]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [intervalIntegral.integral_const_mul]; ring
      · exact (by fun_prop : Continuous fun t : ℝ =>
          a i * b j * (Real.cos (lam i * t) * Real.cos (mu j * t))).intervalIntegrable _ _
    · exact (continuous_finset_sum _ (fun j _ => by fun_prop)).intervalIntegrable _ _
  simp_rw [e]
  have key := tendsto_finset_sum S (fun i hi => tendsto_finset_sum S' (fun j hj =>
    (tendsto_mean_cos_mul_cos (hsub i hi j hj) (hadd i hi j hj)).const_mul (a i * b j)))
  simp only [mul_zero, Finset.sum_const_zero] at key
  exact key

/-- **Two prime scales are linearly uncorrelated.** For disjoint finite sets of integers `≥ 2`, the clock parts
`Σ_{n ∈ A} w_n cos(t log n)` and `Σ_{m ∈ B} w_m cos(t log m)` have time-averaged product `→ 0`. -/
theorem tendsto_mean_prime_scales (A B : Finset ℕ) (w : ℕ → ℝ) (hdisj : Disjoint A B)
    (hA : ∀ n ∈ A, 2 ≤ n) (hB : ∀ m ∈ B, 2 ≤ m) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, (∑ n ∈ A, w n * Real.cos (Real.log n * t)) *
      (∑ m ∈ B, w m * Real.cos (Real.log m * t))) / T) atTop (𝓝 0) := by
  refine tendsto_mean_disjoint_scales A B w (fun n => Real.log n) w (fun m => Real.log m) ?_ ?_
  · intro n hn m hm h
    have hnm : n ≠ m := fun h' => Finset.disjoint_left.mp hdisj hn (h' ▸ hm)
    have hn0 : (0 : ℝ) < n := by have := hA n hn; exact_mod_cast (by omega : 0 < n)
    have hm0 : (0 : ℝ) < m := by have := hB m hm; exact_mod_cast (by omega : 0 < m)
    have : (n : ℝ) = m := Real.log_injOn_pos (Set.mem_Ioi.mpr hn0) (Set.mem_Ioi.mpr hm0) (by linarith)
    exact hnm (by exact_mod_cast this)
  · intro n hn m hm
    have hn1 : (1 : ℝ) < n := by have := hA n hn; exact_mod_cast (by omega : 1 < n)
    have hm1 : (1 : ℝ) < m := by have := hB m hm; exact_mod_cast (by omega : 1 < m)
    have := Real.log_pos hn1
    have := Real.log_pos hm1
    linarith

/-! ### Just left of a zero, the log-derivative points left -/

/-- **Left of a zero.** If `f` is analytic at `ρ` with a zero of finite order there, then arbitrarily close to the left of
`ρ` on the horizontal through it, `f ≠ 0` and `Re (f'/f) < 0`. -/
theorem re_logDeriv_neg_left_of_zero {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (hz : f ρ = 0)
    (hfin : analyticOrderAt f ρ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ f (ρ - δ) ≠ 0 ∧ (deriv f (ρ - δ) / f (ρ - δ)).re < 0 := by
  set m := analyticOrderNatAt f ρ with hm
  have hm1 : 1 ≤ m := by
    have hne0 : analyticOrderAt f ρ ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hf, hz⟩
    by_contra hlt
    push_neg at hlt
    have h0 : m = 0 := by omega
    apply hne0
    rw [← Nat.cast_analyticOrderNatAt hfin, ← hm, h0]
    exact Nat.cast_zero
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨g, hg, hg0, hev⟩ := (hf.analyticOrderAt_eq_natCast (n := m)).mp (Nat.cast_analyticOrderNatAt hfin).symm
  set M : ℝ := (deriv g ρ / g ρ).re + 1 with hM
  have hq : ContinuousAt (fun z => (deriv g z / g z).re) ρ :=
    Complex.continuous_re.continuousAt.comp ((hg.deriv.continuousAt).div hg.continuousAt hg0)
  have h4 : ∀ᶠ z in 𝓝 ρ, (deriv g z / g z).re < M :=
    hq.eventually (gt_mem_nhds (by rw [hM]; linarith))
  have h3 : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hev.eventually_nhds.and (hg.eventually_analyticAt.and (h3.and h4)))
  set δ : ℝ := min (min (r / 2) (ε / 2)) (1 / (|M| + 2)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδr : δ < r := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hδM : δ ≤ 1 / (|M| + 2) := min_le_right _ _
  set z : ℂ := ρ - (δ : ℂ) with hz_def
  have hzr : z - ρ = -(δ : ℂ) := by rw [hz_def]; ring
  have hzdist : dist z ρ < r := by
    rw [dist_eq_norm, hzr, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le]; exact hδr
  obtain ⟨hloc, hgan, hgz, hqz⟩ := hball hzdist
  have hzρ : z - ρ ≠ 0 := by rw [hzr]; exact neg_ne_zero.mpr (by exact_mod_cast hδ0.ne')
  have hfz : f z = (z - ρ) ^ m * g z := by simpa [smul_eq_mul] using hloc.self_of_nhds
  have hderiv : deriv f z = (m : ℂ) * (z - ρ) ^ k * g z + (z - ρ) ^ m * deriv g z := by
    have hloc' : f =ᶠ[𝓝 z] fun w => (w - ρ) ^ m * g w := by
      filter_upwards [hloc] with w hw; simpa [smul_eq_mul] using hw
    rw [hloc'.deriv_eq]
    have hd : HasDerivAt (fun w => (w - ρ) ^ m * g w)
        ((m : ℂ) * (z - ρ) ^ (m - 1) * 1 * g z + (z - ρ) ^ m * deriv g z) z :=
      (((hasDerivAt_id' z).sub_const ρ).fun_pow m).fun_mul hgan.differentiableAt.hasDerivAt
    rw [hd.deriv, hk]
    simp only [Nat.add_sub_cancel, mul_one]
  have hfz0 : f z ≠ 0 := by rw [hfz]; exact mul_ne_zero (pow_ne_zero _ hzρ) hgz
  have hratio : deriv f z / f z = (m : ℂ) / (z - ρ) + deriv g z / g z := by
    rw [hderiv, hfz, hk]
    field_simp
    ring
  refine ⟨δ, hδ0, hδε, hfz0, ?_⟩
  rw [hratio, Complex.add_re, hzr]
  have hre : ((m : ℂ) / -(δ : ℂ)).re = -(m / δ) := by
    rw [show ((m : ℂ) / -(δ : ℂ)) = ((-(m / δ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hre]
  have hmδ : 1 / δ ≤ m / δ := div_le_div_of_nonneg_right (by exact_mod_cast hm1) hδ0.le
  have hinv : |M| + 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    have := mul_le_mul_of_nonneg_left hδM (by positivity : (0 : ℝ) ≤ |M| + 2)
    rw [mul_one_div_cancel (by positivity : (|M| + 2) ≠ 0)] at this
    linarith
  have := le_abs_self M
  linarith

/-- **Every zero is a point dipole.** If `f` is analytic at `ρ` with a zero of finite order, then for every bound `B`
and every `ε > 0` there is `0 < δ < ε` such that, on the horizontal through `ρ`, the field `Re (f'/f)` is below `-B` at
`ρ - δ` and above `B` at `ρ + δ`: infinitely negative just left of the zero and infinitely positive just right of it. -/
theorem re_logDeriv_dipole {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (hz : f ρ = 0)
    (hfin : analyticOrderAt f ρ ≠ ⊤) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ f (ρ - δ) ≠ 0 ∧ f (ρ + δ) ≠ 0 ∧
      (deriv f (ρ - δ) / f (ρ - δ)).re < -B ∧ B < (deriv f (ρ + δ) / f (ρ + δ)).re := by
  set m := analyticOrderNatAt f ρ with hm
  have hm1 : 1 ≤ m := by
    have hne0 : analyticOrderAt f ρ ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hf, hz⟩
    by_contra hlt
    push_neg at hlt
    have h0 : m = 0 := by omega
    apply hne0
    rw [← Nat.cast_analyticOrderNatAt hfin, ← hm, h0]
    exact Nat.cast_zero
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨g, hg, hg0, hev⟩ := (hf.analyticOrderAt_eq_natCast (n := m)).mp (Nat.cast_analyticOrderNatAt hfin).symm
  set q : ℂ → ℝ := fun z => (deriv g z / g z).re with hqdef
  set M : ℝ := |q ρ| + 1 with hM
  have hq : ContinuousAt q ρ :=
    Complex.continuous_re.continuousAt.comp ((hg.deriv.continuousAt).div hg.continuousAt hg0)
  have h4 : ∀ᶠ z in 𝓝 ρ, |q z - q ρ| < 1 := by
    have := hq.eventually (Metric.ball_mem_nhds (q ρ) one_pos)
    filter_upwards [this] with z hz'; simpa [Real.dist_eq] using hz'
  have h3 : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hev.eventually_nhds.and (hg.eventually_analyticAt.and (h3.and h4)))
  -- the ratio formula at any nearby point off ρ
  have key : ∀ z : ℂ, dist z ρ < r → z ≠ ρ →
      f z ≠ 0 ∧ deriv f z / f z = (m : ℂ) / (z - ρ) + deriv g z / g z ∧ |q z| ≤ M := by
    intro z hzd hzne
    obtain ⟨hloc, hgan, hgz, hqz⟩ := hball hzd
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr hzne
    have hfz : f z = (z - ρ) ^ m * g z := by simpa [smul_eq_mul] using hloc.self_of_nhds
    have hderiv : deriv f z = (m : ℂ) * (z - ρ) ^ k * g z + (z - ρ) ^ m * deriv g z := by
      have hloc' : f =ᶠ[𝓝 z] fun w => (w - ρ) ^ m * g w := by
        filter_upwards [hloc] with w hw; simpa [smul_eq_mul] using hw
      rw [hloc'.deriv_eq]
      have hd : HasDerivAt (fun w => (w - ρ) ^ m * g w)
          ((m : ℂ) * (z - ρ) ^ (m - 1) * 1 * g z + (z - ρ) ^ m * deriv g z) z :=
        (((hasDerivAt_id' z).sub_const ρ).fun_pow m).fun_mul hgan.differentiableAt.hasDerivAt
      rw [hd.deriv, hk]
      simp only [Nat.add_sub_cancel, mul_one]
    have hfz0 : f z ≠ 0 := by rw [hfz]; exact mul_ne_zero (pow_ne_zero _ hzρ) hgz
    refine ⟨hfz0, ?_, ?_⟩
    · rw [hderiv, hfz, hk]; field_simp; ring
    · have := abs_sub_abs_le_abs_sub (q z) (q ρ)
      rw [hM]; linarith
  set δ : ℝ := min (min (r / 2) (ε / 2)) (1 / (M + |B| + 2)) with hδ
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδr : δ < r := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hδM : δ ≤ 1 / (M + |B| + 2) := min_le_right _ _
  have hinv : M + |B| + 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    have := mul_le_mul_of_nonneg_left hδM (by positivity : (0 : ℝ) ≤ M + |B| + 2)
    rw [mul_one_div_cancel (by positivity : (M + |B| + 2) ≠ 0)] at this
    linarith
  have hmδ : 1 / δ ≤ m / δ := div_le_div_of_nonneg_right (by exact_mod_cast hm1) hδ0.le
  have hdist : ∀ s : ℝ, |s| = δ → dist (ρ + s) ρ < r := by
    intro s hs
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, hs]; exact hδr
  have hBle := le_abs_self B
  have hBge := neg_abs_le B
  -- left point
  obtain ⟨hfl, hrl, hql⟩ := key (ρ + ((-δ : ℝ) : ℂ)) (hdist (-δ) (by rw [abs_neg, abs_of_pos hδ0]))
    (by intro h; have : ((-δ : ℝ) : ℂ) = 0 := by linear_combination h
        exact (neg_ne_zero.mpr hδ0.ne') (by exact_mod_cast this))
  -- right point
  obtain ⟨hfr, hrr, hqr⟩ := key (ρ + ((δ : ℝ) : ℂ)) (hdist δ (abs_of_pos hδ0))
    (by intro h; have : ((δ : ℝ) : ℂ) = 0 := by linear_combination h
        exact hδ0.ne' (by exact_mod_cast this))
  have eL : ρ + ((-δ : ℝ) : ℂ) = ρ - δ := by push_cast; ring
  have eR : ρ + ((δ : ℝ) : ℂ) = ρ + δ := rfl
  rw [eL] at hfl hrl hql
  rw [eR] at hfr hrr hqr
  refine ⟨δ, hδ0, hδε, hfl, hfr, ?_, ?_⟩
  · rw [hrl, Complex.add_re, show ρ - (δ : ℂ) - ρ = -(δ : ℂ) by ring,
      show ((m : ℂ) / -(δ : ℂ)) = ((-(m / δ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have hqlb := (abs_le.mp hql).2
    change -(m / δ) + q (ρ - δ) < -B
    linarith
  · rw [hrr, Complex.add_re, show ρ + (δ : ℂ) - ρ = (δ : ℂ) by ring,
      show ((m : ℂ) / (δ : ℂ)) = ((m / δ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have hqrb := (abs_le.mp hqr).1
    change B < m / δ + q (ρ + δ)
    linarith

/-- Non-vacuity of `re_logDeriv_dipole`: `f(z) = z` has a zero of finite order at `0`. -/
theorem re_logDeriv_dipole_nonvacuous :
    ∃ (f : ℂ → ℂ) (ρ : ℂ), AnalyticAt ℂ f ρ ∧ f ρ = 0 ∧ analyticOrderAt f ρ ≠ ⊤ := by
  refine ⟨fun z => z, 0, analyticAt_id, rfl, ?_⟩
  have h : analyticOrderAt (fun z : ℂ => z) 0 = (1 : ℕ) :=
    (analyticAt_id.analyticOrderAt_eq_natCast (n := 1)).mpr
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall (by simp)⟩
  rw [h]; exact ENat.coe_ne_top 1

/-! ### The ξ-wall -/

/-- `ξ(s) = s(s - 1)Λ₀(s) + 1`, entire; it equals `s(s - 1)Λ(s)` off `0, 1`. -/
noncomputable def riemannXi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma riemannXi_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [riemannXi, completedRiemannZeta_eq]
  field_simp
  ring

lemma differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

/-- **The ξ-wall implies RH.** If the ξ-trail never turns clockwise right of the critical line
(`Re (ξ'/ξ) ≥ 0` wherever `ξ ≠ 0` and `Re s > 1/2`), the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_xi_wall
    (h : ∀ s : ℂ, 1 / 2 < s.re → riemannXi s ≠ 0 → 0 ≤ (deriv riemannXi s / riemannXi s).re) :
    RiemannHypothesis := by
  intro ρ hρ htriv h1
  by_contra hre
  obtain ⟨ρ', hz', h1', hgt⟩ := exists_zero_re_gt hρ htriv h1 hre
  have hρ'0 : ρ' ≠ 0 := by intro h; rw [h] at hgt; simp at hgt; linarith
  have hre0 : 0 < ρ'.re := by linarith
  have hxi0 : riemannXi ρ' = 0 := by
    rw [riemannXi_eq hρ'0 h1', completed_eq_Gammaℝ_mul hre0, hz']; ring
  have hfin : analyticOrderAt riemannXi ρ' ≠ ⊤ := by
    intro htop
    apply analyticOrderAt_zeta_ne_top h1'
    rw [analyticOrderAt_eq_top] at htop ⊢
    have hopen : ∀ᶠ z in 𝓝 ρ', z ≠ 0 ∧ z ≠ 1 ∧ 0 < z.re :=
      (isOpen_ne.inter (isOpen_ne.inter (isOpen_lt continuous_const Complex.continuous_re))).mem_nhds
        ⟨hρ'0, h1', hre0⟩
    filter_upwards [htop, hopen] with z hz ⟨hz0, hz1, hzre⟩
    rw [riemannXi_eq hz0 hz1, completed_eq_Gammaℝ_mul hzre] at hz
    have hG : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos hzre
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h (mul_ne_zero hz0 hz1')
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hG
      · exact h
  obtain ⟨δ, hδ, hδε, hne, hneg⟩ := re_logDeriv_neg_left_of_zero (differentiable_riemannXi.analyticAt ρ')
    hxi0 hfin (ε := ρ'.re - 1 / 2) (by linarith)
  have hre' : 1 / 2 < (ρ' - (δ : ℂ)).re := by simp; linarith
  have := h (ρ' - δ) hre' hne
  linarith

/-- On the open set `s ≠ 0, 1`, `ξ'/ξ = 1/s + 1/(s - 1) + Λ'/Λ`. -/
lemma xi_logDeriv_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hΛ : completedRiemannZeta s ≠ 0) :
    deriv riemannXi s / riemannXi s = 1 / s + 1 / (s - 1) + deriv completedRiemannZeta s / completedRiemannZeta s := by
  have hU : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} := isOpen_ne.inter isOpen_ne
  have hev : riemannXi =ᶠ[𝓝 s] fun z => z * (z - 1) * completedRiemannZeta z := by
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with z hz
    exact riemannXi_eq hz.1 hz.2
  have hΛd : DifferentiableAt ℂ completedRiemannZeta s := differentiableAt_completedZeta h0 h1
  have hd : HasDerivAt (fun z => z * (z - 1) * completedRiemannZeta z)
      ((1 * (s - 1) + s * 1) * completedRiemannZeta s + s * (s - 1) * deriv completedRiemannZeta s) s :=
    ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).sub_const 1)).fun_mul hΛd.hasDerivAt
  rw [hev.deriv_eq, hd.deriv, riemannXi_eq h0 h1]
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

/-- **Boundary law of the wall:** on the critical line, `Re (ξ'/ξ) = 0` (off the zeros). -/
theorem re_xi_logDeriv_crit (t : ℝ) (hΛ : completedRiemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) :
    (deriv riemannXi (1 / 2 + (t : ℂ) * I) / riemannXi (1 / 2 + (t : ℂ) * I)).re = 0 := by
  rw [xi_logDeriv_eq (loop_crit_ne_zero t) (loop_crit_ne_one t) hΛ, Complex.add_re, Complex.add_re]
  have hre : (deriv completedRiemannZeta (1 / 2 + (t : ℂ) * I)).re = 0 := completed_crit_deriv_re t
  have him : (completedRiemannZeta (1 / 2 + (t : ℂ) * I)).im = 0 := completedRiemannZeta_critical_real t
  have hΛΛ : (deriv completedRiemannZeta (1 / 2 + (t : ℂ) * I) / completedRiemannZeta (1 / 2 + (t : ℂ) * I)).re = 0 := by
    rw [Complex.div_re, hre, him]; simp
  rw [hΛΛ]
  have e1 : (1 / (1 / 2 + (t : ℂ) * I)).re = (1 / 2) / (1 / 4 + t ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp; ring_nf
  have e2 : (1 / (1 / 2 + (t : ℂ) * I - 1)).re = -(1 / 2) / (1 / 4 + t ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp; ring_nf
  rw [e1, e2]
  ring

/-- **Far-right law of the wall:** for `1 < σ < 2`, `Re (ξ'/ξ)(σ + it) > 0` at all large heights (Euler product + lens). -/
theorem re_xi_logDeriv_pos_far_right {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → riemannXi ((σ : ℂ) + t * I) ≠ 0 ∧
      0 < (deriv riemannXi ((σ : ℂ) + t * I) / riemannXi ((σ : ℂ) + t * I)).re := by
  set C : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ with hC
  have hsumσ : Summable (fun n : ℕ => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ1))
  have hC0 : 0 ≤ C := tsum_nonneg (fun n => norm_nonneg _)
  refine ⟨max 1 (2 * π * Real.exp (2 * C + 4)), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htbig : 2 * π * Real.exp (2 * C + 4) ≤ t := le_trans (le_max_right _ _) ht
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
  have hsre0 : 0 < s.re := by rw [hsre]; linarith
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hsre]; exact hσ1)
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hsre0
  have hΛ : completedRiemannZeta s ≠ 0 := by rw [completed_eq_Gammaℝ_mul hsre0]; exact mul_ne_zero hG hζ
  have hxi : riemannXi s ≠ 0 := by
    rw [riemannXi_eq hs0 hs1]; exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hΛ
  refine ⟨hxi, ?_⟩
  rw [xi_logDeriv_eq hs0 hs1 hΛ, Complex.add_re, Complex.add_re]
  -- the two pole terms have positive real part
  have hp1 : 0 < (1 / s).re := by
    rw [one_div, Complex.inv_re]; exact div_pos (by rw [hsre]; linarith) (Complex.normSq_pos.mpr hs0)
  have hp2 : 0 < (1 / (s - 1)).re := by
    rw [one_div, Complex.inv_re]
    exact div_pos (by simp [hs]; linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hs1))
  -- Λ'/Λ = Γ'/Γ + ζ'/ζ
  have hΛ' : deriv completedRiemannZeta s = deriv Gammaℝ s * riemannZeta s + Gammaℝ s * deriv riemannZeta s :=
    (loop_deriv_completed_eventuallyEq hsre0 hs1).eq_of_nhds
  have hsplit : deriv completedRiemannZeta s / completedRiemannZeta s =
      deriv Gammaℝ s / Gammaℝ s + deriv riemannZeta s / riemannZeta s := by
    rw [hΛ', completed_eq_Gammaℝ_mul hsre0]; field_simp
  rw [hsplit, Complex.add_re]
  -- lens bound
  have hlens := lens_re_logDeriv_ge (σ := σ) (t := t) ht1 (by linarith) hσ2
  have hlog : C + 2 ≤ 1 / 2 * Real.log (t / (2 * π)) := by
    have hpos : 0 < 2 * π * Real.exp (2 * C + 4) := by positivity
    have h1 : Real.exp (2 * C + 4) ≤ t / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have ht2 : 1 / t ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  -- Euler product bound on ζ'/ζ
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) (by rw [hsre]; exact hσ1)
  have hζbound : -C ≤ (deriv riemannZeta s / riemannZeta s).re := by
    have e : deriv riemannZeta s / riemannZeta s =
        -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
      rw [hL]; ring
    rw [e, Complex.neg_re]
    have hnorm : ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ ≤ C := by
      have hterm : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ =
          ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ := by
        intro n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsre, Complex.ofReal_re]
      have hsums : Summable (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖) :=
        hsumσ.congr (fun n => (hterm n).symm)
      calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
          ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsums
        _ = C := by rw [hC]; exact tsum_congr hterm
    have := Complex.abs_re_le_norm (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)
    have := (abs_le.mp (this.trans hnorm)).2
    linarith
  linarith

end Generations
