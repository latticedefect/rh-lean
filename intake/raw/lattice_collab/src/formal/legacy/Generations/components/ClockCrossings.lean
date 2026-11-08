import Mathlib

/-!
# Crossings of the critical trail and the Euler clock (V69b)

On the critical line the trail's velocity is `ζ(1/2 + iu) = e^{-iθ(u)} Z(u)` (`zeta_crit_eq`, `heading_eq_exp`): it is
steered by the Euler clock `θ` and has real signed speed `Z`; it stops (a cusp, a *touchdown*) exactly at the zeros of
`Z`. A self-crossing over `[t₁, t₂]` is a vanishing integral `∫_{t₁}^{t₂} ζ(1/2 + iu) du = 0`. Write
`Φ = θ(t₂) - θ(t₁)` for the clock angle it spans.

**Clock obstruction.** Projecting on the direction `i e^{iα}` gives the real integrand `sin(θ(u) - α) Z(u)`
(`cc_proj_eq`); it must integrate to `0`.
* **`crossing_needs_halfTurn`**: a touchdown-free vanishing integral spans more than half a turn of the clock, `Φ > π`.
* **`crossing_one_touchdown`**: if `Z` changes sign exactly once inside, at `γ`, the window reaches more than half a turn
  beyond `γ` on one side.
* **`short_crossing_two_touchdowns`**: every vanishing integral with `Φ ≤ π` contains at least two touchdowns.

**Index and drift.** `crossIndex t₁ t₂ = Z(t₁) Z(t₂) sin Φ`.
* **`chord_jacobian_crit`**: the Jacobian of the chord map `(m, d) ↦ T(m + d) - T(m - d)` is `2 · crossIndex`
  (`chord_partials` gives its two columns). So the drift sign `ε` of `critical_crossing_drift` is the local index of the
  crossing as a zero of the chord map.
* `sin_parity`: for `jπ < Φ < (j+1)π`, `(-1)^j sin Φ > 0`, so `ε = sign(Z(t₁) Z(t₂)) · (-1)^j`.
* **`crossIndex_parity`**: `ε = (-1)^(k + ⌊Φ/π⌋)` in sign form. **`bridge_indices_opposite`**: the two crossings of a
  bridge (even number of touchdowns, one inside and one beyond the clock half-turn) have opposite indices.
* **`touchdownFree_crossing`**, **`oneTouchdown_crossing`**: with `Φ < 2π`, a touchdown-free crossing has
  `crossIndex < 0` and a crossing with one sign change has `crossIndex > 0`.
* **`critical_crossing_drifts_left`** / **`_right`**: the corresponding curves of window zeros move left / right.

**Pairing along a strand.**
* **`strand_tangency`**: if a curve of window zeros returns to the same `σ` (two consecutive crossings of one line),
  then in between there is a tangency: the two passages of the crossing are parallel, `Im(ζ₋ conj ζ₊) = 0`.
-/

open Complex Real Set Filter Topology ComplexConjugate

namespace Generations

/-! ### Continuity of `Z`, monotonicity of the clock -/

lemma continuous_hardyZ : Continuous hardyZ := by
  have hp : Continuous (fun t : ℝ => (1 / 2 : ℂ) + t * I) := by fun_prop
  have hΛ : Continuous (fun t : ℝ => completedRiemannZeta (1 / 2 + t * I)) := by
    rw [continuous_iff_continuousAt]; intro t
    exact ContinuousAt.comp (g := completedRiemannZeta)
      (differentiableAt_completedZeta (loop_crit_ne_zero t) (loop_crit_ne_one t)).continuousAt hp.continuousAt
  have hG : Continuous (fun t : ℝ => Gammaℝ (1 / 2 + t * I)) := by
    rw [continuous_iff_continuousAt]; intro t
    exact ContinuousAt.comp (g := Gammaℝ) (loop_analyticAt_Gammaℝ (by simp)).continuousAt hp.continuousAt
  exact (Complex.continuous_re.comp hΛ).div (continuous_norm.comp hG)
    (fun t => norm_ne_zero_iff.mpr (Gammaℝ_crit_ne_zero t))

lemma cc_rate_pos {a : ℝ} (ha : 7 ≤ a) : 0 < 1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hx : 0 < a / (2 * π) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  rw [inv_div] at hlog
  have h1 : 2 * π / a ≤ 2 * 3.15 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2 : 1 / a ^ 2 ≤ 1 / 49 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- The Euler clock runs strictly forward from height `7`. -/
lemma cc_theta_lt {a b : ℝ} (ha : 7 ≤ a) (hab : a < b) : rsTheta a < rsTheta b := by
  have h := rsTheta_rate (by linarith : (1 : ℝ) ≤ a) hab.le
  have hp := cc_rate_pos ha
  have : 0 < (1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2) * (b - a) := mul_pos hp (by linarith)
  linarith

/-! ### Sign bookkeeping -/

lemma cc_const_sign {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hne : ∀ u ∈ Ioo a b, f u ≠ 0) :
    (∀ u ∈ Ioo a b, 0 < f u) ∨ (∀ u ∈ Ioo a b, f u < 0) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨u, hu, hfu⟩, ⟨v, hv, hfv⟩⟩ := h
  have hu0 : f u < 0 := lt_of_le_of_ne hfu (hne u hu)
  have hv0 : 0 < f v := lt_of_le_of_ne hfv (Ne.symm (hne v hv))
  rcases le_total u v with huv | hvu
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc huv hf.continuousOn ⟨hu0.le, hv0.le⟩
    exact hne w ⟨by linarith [hu.1, hw.1], by linarith [hv.2, hw.2]⟩ hw0
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hvu hf.continuousOn ⟨hu0.le, hv0.le⟩
    exact hne w ⟨by linarith [hv.1, hw.1], by linarith [hu.2, hw.2]⟩ hw0

lemma cc_same_sign {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hne : ∀ u ∈ Ioo a b, f u ≠ 0)
    {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) : 0 < f u * f v := by
  rcases cc_const_sign hf hne with h | h
  · exact mul_pos (h u hu) (h v hv)
  · exact mul_pos_of_neg_of_neg (h u hu) (h v hv)

lemma cc_sign_trans {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  have hb : b ≠ 0 := by rintro rfl; simp at h1
  have hb2 : 0 < b ^ 2 := by positivity
  have : 0 < b ^ 2 * (a * c) := by nlinarith
  exact pos_of_mul_pos_right this hb2.le

lemma cc_sign_trans_neg {a b c : ℝ} (h1 : a * b < 0) (h2 : 0 < b * c) : a * c < 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at h2
  have hb2 : 0 < b ^ 2 := by positivity
  have : b ^ 2 * (a * c) < 0 := by nlinarith
  by_contra h
  push_neg at h
  have := mul_nonneg hb2.le h
  linarith

/-! ### The projected integrand `sin(θ - α) Z` -/

/-- Projection of the critical velocity on `i e^{iα}`: `Re(i e^{iα} ζ(1/2 + iu)) = sin(θ(u) - α) Z(u)`. -/
lemma cc_proj_eq (α u : ℝ) :
    (I * exp ((α : ℂ) * I) * riemannZeta (1 / 2 + u * I)).re = Real.sin (rsTheta u - α) * hardyZ u := by
  rw [zeta_crit_eq, heading_eq_exp]
  have e : I * exp ((α : ℂ) * I) * (exp (-(rsTheta u : ℂ) * I) * (hardyZ u : ℂ)) =
      (I * exp (((α - rsTheta u : ℝ) : ℂ) * I)) * (hardyZ u : ℂ) := by
    rw [show (((α - rsTheta u : ℝ) : ℂ) * I) = (α : ℂ) * I + (-(rsTheta u : ℂ) * I) by push_cast; ring,
      Complex.exp_add]
    ring
  rw [e, Complex.re_mul_ofReal, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, show rsTheta u - α = -(α - rsTheta u) by ring, Real.sin_neg]
  ring

lemma cc_continuous_proj (α : ℝ) : Continuous (fun u : ℝ => Real.sin (rsTheta u - α) * hardyZ u) := by
  have h : (fun u : ℝ => Real.sin (rsTheta u - α) * hardyZ u) =
      fun u : ℝ => (I * exp ((α : ℂ) * I) * riemannZeta (1 / 2 + (u : ℂ) * I)).re := funext fun u => (cc_proj_eq α u).symm
  rw [h]
  exact Complex.continuous_re.comp (continuous_const.mul continuous_zeta_crit)

/-- A vanishing integral of the critical trail kills every projection. -/
lemma cc_proj_integral_zero (α : ℝ) {t₁ t₂ : ℝ} (hcross : ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) = 0) :
    ∫ u in t₁..t₂, Real.sin (rsTheta u - α) * hardyZ u = 0 := by
  have h : (fun u : ℝ => Real.sin (rsTheta u - α) * hardyZ u) =
      fun u : ℝ => (I * exp ((α : ℂ) * I) * riemannZeta (1 / 2 + (u : ℂ) * I)).re := funext fun u => (cc_proj_eq α u).symm
  rw [h]
  have hint : IntervalIntegrable (fun u : ℝ => I * exp ((α : ℂ) * I) * riemannZeta (1 / 2 + u * I))
      MeasureTheory.volume t₁ t₂ := (continuous_const.mul continuous_zeta_crit).intervalIntegrable _ _
  have hc := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hc
  rw [hc, intervalIntegral.integral_const_mul, hcross, mul_zero, Complex.zero_re]

/-- Two-piece positivity: a continuous `g` with `c g > 0` on `(a, γ)` and `(γ, b)` has `∫_a^b g ≠ 0`. -/
lemma cc_integral_ne_zero {g : ℝ → ℝ} (hg : Continuous g) {a γ b c : ℝ} (haγ : a < γ) (hγb : γ < b)
    (h1 : ∀ u ∈ Ioo a γ, 0 < c * g u) (h2 : ∀ u ∈ Ioo γ b, 0 < c * g u) : ∫ u in a..b, g u ≠ 0 := by
  intro h
  have hc : Continuous (fun u => c * g u) := continuous_const.mul hg
  have i1 := intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable a γ) h1 haγ
  have i2 := intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable γ b) h2 hγb
  have hsum : (∫ u in a..γ, c * g u) + (∫ u in γ..b, c * g u) = c * ∫ u in a..b, g u := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a γ) (hc.intervalIntegrable γ b),
      intervalIntegral.integral_const_mul]
  rw [h, mul_zero] at hsum
  linarith

/-! ### The clock obstruction -/

/-- **Core obstruction.** Split `(t₁, t₂)` at `γ` into two touchdown-free pieces, with midpoints `p₁, p₂`. If `Z` has
the same sign on both pieces, a vanishing integral spans `Φ > π`; if the signs differ, it reaches more than `π` beyond
`γ` on one side. -/
lemma cc_core {t₁ γ t₂ : ℝ} (h7 : 7 ≤ t₁) (h1 : t₁ < γ) (h2 : γ < t₂)
    (hZ1 : ∀ u ∈ Ioo t₁ γ, hardyZ u ≠ 0) (hZ2 : ∀ u ∈ Ioo γ t₂, hardyZ u ≠ 0)
    (hcross : ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) = 0) :
    (0 < hardyZ ((t₁ + γ) / 2) * hardyZ ((γ + t₂) / 2) → π < rsTheta t₂ - rsTheta t₁) ∧
    (hardyZ ((t₁ + γ) / 2) * hardyZ ((γ + t₂) / 2) < 0 →
      π < rsTheta t₂ - rsTheta γ ∨ π < rsTheta γ - rsTheta t₁) := by
  set p₁ := (t₁ + γ) / 2 with hp₁
  set p₂ := (γ + t₂) / 2 with hp₂
  have hp₁m : p₁ ∈ Ioo t₁ γ := ⟨by rw [hp₁]; linarith, by rw [hp₁]; linarith⟩
  have hp₂m : p₂ ∈ Ioo γ t₂ := ⟨by rw [hp₂]; linarith, by rw [hp₂]; linarith⟩
  have hθ : ∀ u v : ℝ, t₁ ≤ u → u < v → rsTheta u < rsTheta v := fun u v hu huv =>
    cc_theta_lt (by linarith) huv
  refine ⟨fun hsame => ?_, fun hopp => ?_⟩
  · -- same sign: project with `α = θ(t₁)`
    by_contra hΦ
    push_neg at hΦ
    have hsin : ∀ u ∈ Ioo t₁ t₂, 0 < Real.sin (rsTheta u - rsTheta t₁) := by
      intro u hu
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [hθ t₁ u le_rfl hu.1]
      · linarith [hθ u t₂ hu.1.le hu.2]
    refine cc_integral_ne_zero (cc_continuous_proj (rsTheta t₁)) h1 h2 (c := hardyZ p₁) ?_ ?_
      (cc_proj_integral_zero _ hcross)
    · intro u hu
      have hs := hsin u ⟨hu.1, by linarith [hu.2]⟩
      have hz := cc_same_sign continuous_hardyZ hZ1 hp₁m hu
      have e : hardyZ p₁ * (Real.sin (rsTheta u - rsTheta t₁) * hardyZ u) =
          Real.sin (rsTheta u - rsTheta t₁) * (hardyZ p₁ * hardyZ u) := by ring
      rw [e]; exact mul_pos hs hz
    · intro u hu
      have hs := hsin u ⟨by linarith [hu.1], hu.2⟩
      have hz := cc_sign_trans hsame (cc_same_sign continuous_hardyZ hZ2 hp₂m hu)
      have e : hardyZ p₁ * (Real.sin (rsTheta u - rsTheta t₁) * hardyZ u) =
          Real.sin (rsTheta u - rsTheta t₁) * (hardyZ p₁ * hardyZ u) := by ring
      rw [e]; exact mul_pos hs hz
  · -- opposite signs: project with `α = θ(γ)`
    by_contra hΦ
    push_neg at hΦ
    refine cc_integral_ne_zero (cc_continuous_proj (rsTheta γ)) h1 h2 (c := hardyZ p₂) ?_ ?_
      (cc_proj_integral_zero _ hcross)
    · intro u hu
      have hs : Real.sin (rsTheta u - rsTheta γ) < 0 := by
        apply Real.sin_neg_of_neg_of_neg_pi_lt
        · linarith [hθ u γ hu.1.le hu.2]
        · linarith [hθ t₁ u le_rfl hu.1, hΦ.2]
      have hopp' : hardyZ p₂ * hardyZ p₁ < 0 := by rw [mul_comm]; exact hopp
      have hz := cc_sign_trans_neg hopp' (cc_same_sign continuous_hardyZ hZ1 hp₁m hu)
      have e : hardyZ p₂ * (Real.sin (rsTheta u - rsTheta γ) * hardyZ u) =
          Real.sin (rsTheta u - rsTheta γ) * (hardyZ p₂ * hardyZ u) := by ring
      rw [e]; exact mul_pos_of_neg_of_neg hs hz
    · intro u hu
      have hs : 0 < Real.sin (rsTheta u - rsTheta γ) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · linarith [hθ γ u h1.le hu.1]
        · linarith [hθ u t₂ (by linarith [hu.1]) hu.2, hΦ.1]
      have hz := cc_same_sign continuous_hardyZ hZ2 hp₂m hu
      have e : hardyZ p₂ * (Real.sin (rsTheta u - rsTheta γ) * hardyZ u) =
          Real.sin (rsTheta u - rsTheta γ) * (hardyZ p₂ * hardyZ u) := by ring
      rw [e]; exact mul_pos hs hz

/-- **Half-turn law.** A touchdown-free vanishing integral of the critical trail spans more than half a turn of the
Euler clock. -/
theorem crossing_needs_halfTurn {t₁ t₂ : ℝ} (h7 : 7 ≤ t₁) (h12 : t₁ < t₂)
    (hZ : ∀ u ∈ Ioo t₁ t₂, hardyZ u ≠ 0) (hcross : ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) = 0) :
    π < rsTheta t₂ - rsTheta t₁ := by
  set γ := (t₁ + t₂) / 2 with hγ
  have h1 : t₁ < γ := by rw [hγ]; linarith
  have h2 : γ < t₂ := by rw [hγ]; linarith
  have hZ1 : ∀ u ∈ Ioo t₁ γ, hardyZ u ≠ 0 := fun u hu => hZ u ⟨hu.1, by linarith [hu.2]⟩
  have hZ2 : ∀ u ∈ Ioo γ t₂, hardyZ u ≠ 0 := fun u hu => hZ u ⟨by linarith [hu.1], hu.2⟩
  apply (cc_core h7 h1 h2 hZ1 hZ2 hcross).1
  exact cc_same_sign continuous_hardyZ hZ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- **One-touchdown law.** If `Z` changes sign exactly once inside the window, at `γ`, a vanishing integral reaches
more than half a clock turn beyond `γ` on one side. -/
theorem crossing_one_touchdown {t₁ γ t₂ : ℝ} (h7 : 7 ≤ t₁) (h1 : t₁ < γ) (h2 : γ < t₂)
    (hZ1 : ∀ u ∈ Ioo t₁ γ, hardyZ u ≠ 0) (hZ2 : ∀ u ∈ Ioo γ t₂, hardyZ u ≠ 0)
    {u v : ℝ} (hu : u ∈ Ioo t₁ γ) (hv : v ∈ Ioo γ t₂) (hsign : hardyZ u * hardyZ v < 0)
    (hcross : ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) = 0) :
    π < rsTheta t₂ - rsTheta γ ∨ π < rsTheta γ - rsTheta t₁ := by
  apply (cc_core h7 h1 h2 hZ1 hZ2 hcross).2
  have hp₁ : (t₁ + γ) / 2 ∈ Ioo t₁ γ := ⟨by linarith, by linarith⟩
  have hp₂ : (γ + t₂) / 2 ∈ Ioo γ t₂ := ⟨by linarith, by linarith⟩
  have a := cc_same_sign continuous_hardyZ hZ1 hp₁ hu
  have b := cc_same_sign continuous_hardyZ hZ2 hv hp₂
  have s1 := cc_sign_trans_neg hsign b
  have s2 := cc_sign_trans_neg (by rw [mul_comm]; exact s1) (by rw [mul_comm]; exact a)
  rw [mul_comm]; exact s2

/-- **Short crossings need two touchdowns.** Every vanishing integral of the critical trail spanning at most half a
turn of the clock contains at least two zeros of `Z`. -/
theorem short_crossing_two_touchdowns {t₁ t₂ : ℝ} (h7 : 7 ≤ t₁) (h12 : t₁ < t₂)
    (hΦ : rsTheta t₂ - rsTheta t₁ ≤ π) (hcross : ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) = 0) :
    ∃ γ₁ γ₂ : ℝ, t₁ < γ₁ ∧ γ₁ < γ₂ ∧ γ₂ < t₂ ∧ hardyZ γ₁ = 0 ∧ hardyZ γ₂ = 0 := by
  by_contra hno
  push_neg at hno
  by_cases hz : ∃ γ ∈ Ioo t₁ t₂, hardyZ γ = 0
  · obtain ⟨γ, hγ, hγ0⟩ := hz
    have hZ1 : ∀ u ∈ Ioo t₁ γ, hardyZ u ≠ 0 := fun u hu h0 => hno u γ hu.1 hu.2 hγ.2 h0 hγ0
    have hZ2 : ∀ u ∈ Ioo γ t₂, hardyZ u ≠ 0 := fun u hu h0 => hno γ u hγ.1 hu.1 hu.2 hγ0 h0
    have hcore := cc_core h7 hγ.1 hγ.2 hZ1 hZ2 hcross
    have hθ1 := cc_theta_lt h7 hγ.1
    have hθ2 := cc_theta_lt (by linarith [hγ.1]) hγ.2
    have hp₁ : (t₁ + γ) / 2 ∈ Ioo t₁ γ := ⟨by linarith [hγ.1], by linarith [hγ.1]⟩
    have hp₂ : (γ + t₂) / 2 ∈ Ioo γ t₂ := ⟨by linarith [hγ.2], by linarith [hγ.2]⟩
    rcases lt_or_gt_of_ne (mul_ne_zero (hZ1 _ hp₁) (hZ2 _ hp₂)) with h | h
    · rcases hcore.2 h with h' | h' <;> linarith
    · linarith [hcore.1 h]
  · push_neg at hz
    linarith [crossing_needs_halfTurn h7 h12 hz hcross]

/-! ### The crossing index -/

/-- The index of a critical crossing over `[t₁, t₂]`: `Z(t₁) Z(t₂) sin(θ(t₂) - θ(t₁))`. -/
noncomputable def crossIndex (t₁ t₂ : ℝ) : ℝ := hardyZ t₁ * hardyZ t₂ * Real.sin (rsTheta t₂ - rsTheta t₁)

/-- `Im(ζ(1/2 + it₁) conj ζ(1/2 + it₂)) = crossIndex t₁ t₂`. -/
lemma crit_cross_im (t₁ t₂ : ℝ) :
    (riemannZeta (1 / 2 + t₁ * I) * conj (riemannZeta (1 / 2 + t₂ * I))).im = crossIndex t₁ t₂ := by
  rw [zeta_crit_eq, zeta_crit_eq, heading_eq_exp, heading_eq_exp, crossIndex]
  have key : Complex.exp (-(rsTheta t₁ : ℂ) * I) * (hardyZ t₁ : ℂ) *
      conj (Complex.exp (-(rsTheta t₂ : ℂ) * I) * (hardyZ t₂ : ℂ)) =
      ((hardyZ t₁ * hardyZ t₂ : ℝ) : ℂ) * Complex.exp (((rsTheta t₂ - rsTheta t₁ : ℝ) : ℂ) * I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hc : conj (-(rsTheta t₂ : ℂ) * I) = (rsTheta t₂ : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hc]
    have e2 : ((rsTheta t₂ - rsTheta t₁ : ℝ) : ℂ) * I = -(rsTheta t₁ : ℂ) * I + (rsTheta t₂ : ℂ) * I := by
      push_cast; ring
    rw [e2, Complex.exp_add]
    push_cast
    ring
  rw [key, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The two columns of the chord map's derivative: `∂_m = ζ₊ - ζ₋`, `∂_d = ζ₊ + ζ₋`. -/
theorem chord_partials (m d : ℝ) :
    HasDerivAt (fun m => zetaTrail (m + d) - zetaTrail (m - d))
      (riemannZeta (1 / 2 + ((m + d : ℝ) : ℂ) * I) - riemannZeta (1 / 2 + ((m - d : ℝ) : ℂ) * I)) m ∧
    HasDerivAt (fun d => zetaTrail (m + d) - zetaTrail (m - d))
      (riemannZeta (1 / 2 + ((m + d : ℝ) : ℂ) * I) + riemannZeta (1 / 2 + ((m - d : ℝ) : ℂ) * I)) d := by
  constructor
  · exact (hasDerivAt_zetaTrail (m + d)).comp_add_const.sub (hasDerivAt_zetaTrail (m - d)).comp_sub_const
  · have h := (hasDerivAt_zetaTrail (m + d)).comp_const_add.sub (hasDerivAt_zetaTrail (m - d)).comp_const_sub
    simpa [sub_neg_eq_add] using h

/-- **The drift sign is the local index.** The Jacobian determinant of `(m, d) ↦ T(m + d) - T(m - d)` is
`2 · crossIndex (m - d) (m + d)`. -/
theorem chord_jacobian_crit (t₁ t₂ : ℝ) :
    (riemannZeta (1 / 2 + t₂ * I) - riemannZeta (1 / 2 + t₁ * I)).re *
        (riemannZeta (1 / 2 + t₂ * I) + riemannZeta (1 / 2 + t₁ * I)).im -
      (riemannZeta (1 / 2 + t₂ * I) - riemannZeta (1 / 2 + t₁ * I)).im *
        (riemannZeta (1 / 2 + t₂ * I) + riemannZeta (1 / 2 + t₁ * I)).re = 2 * crossIndex t₁ t₂ := by
  rw [← crit_cross_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **Parity of the clock.** For `jπ < Φ < (j+1)π`, `(-1)^j sin Φ > 0`. -/
lemma sin_parity {Φ : ℝ} (j : ℕ) (h1 : j * π < Φ) (h2 : Φ < (j + 1) * π) : 0 < (-1) ^ j * Real.sin Φ := by
  have e := Real.sin_add_nat_mul_pi (Φ - j * π) j
  rw [sub_add_cancel] at e
  rw [e, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  apply Real.sin_pos_of_pos_of_lt_pi <;> linarith

lemma cc_sin_neg_of_mem {Φ : ℝ} (h1 : π < Φ) (h2 : Φ < 2 * π) : Real.sin Φ < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < Φ - π) (by linarith : Φ - π < π)
  rw [Real.sin_sub_pi] at h
  linarith

/-- **Touchdown-free crossings.** A vanishing integral with `Z ≠ 0` on the whole window spans `Φ > π`; if `Φ < 2π`
its index is negative. -/
theorem touchdownFree_crossing {t₁ t₂ : ℝ} (h7 : 7 ≤ t₁) (h12 : t₁ < t₂)
    (hZ : ∀ u ∈ Icc t₁ t₂, hardyZ u ≠ 0) (hcross : ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) = 0) :
    π < rsTheta t₂ - rsTheta t₁ ∧ (rsTheta t₂ - rsTheta t₁ < 2 * π → crossIndex t₁ t₂ < 0) := by
  have hΦ := crossing_needs_halfTurn h7 h12 (fun u hu => hZ u (Ioo_subset_Icc_self hu)) hcross
  refine ⟨hΦ, fun h2 => ?_⟩
  have hpos : 0 < hardyZ t₁ * hardyZ t₂ := by
    rcases lt_or_gt_of_ne (mul_ne_zero (hZ t₁ (left_mem_Icc.mpr h12.le)) (hZ t₂ (right_mem_Icc.mpr h12.le)))
      with h | h
    · exfalso
      rcases lt_or_gt_of_ne (hZ t₁ (left_mem_Icc.mpr h12.le)) with ha | ha
      · have hb : 0 < hardyZ t₂ := by
          by_contra hb; push_neg at hb; nlinarith
        obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc h12.le continuous_hardyZ.continuousOn ⟨ha.le, hb.le⟩
        exact hZ w hw hw0
      · have hb : hardyZ t₂ < 0 := by
          by_contra hb; push_neg at hb; nlinarith
        obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' h12.le continuous_hardyZ.continuousOn ⟨hb.le, ha.le⟩
        exact hZ w hw hw0
    · exact h
  unfold crossIndex
  exact mul_neg_of_pos_of_neg hpos (cc_sin_neg_of_mem hΦ h2)

/-- **One-touchdown crossings.** If `Z` changes sign exactly once inside the window, a vanishing integral spans
`Φ > π`; if `Φ < 2π` its index is positive. -/
theorem oneTouchdown_crossing {t₁ γ t₂ : ℝ} (h7 : 7 ≤ t₁) (h1 : t₁ < γ) (h2 : γ < t₂)
    (hZ1 : ∀ u ∈ Ico t₁ γ, hardyZ u ≠ 0) (hZ2 : ∀ u ∈ Ioc γ t₂, hardyZ u ≠ 0)
    (hsign : hardyZ t₁ * hardyZ t₂ < 0) (hcross : ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) = 0) :
    π < rsTheta t₂ - rsTheta t₁ ∧ (rsTheta t₂ - rsTheta t₁ < 2 * π → 0 < crossIndex t₁ t₂) := by
  have hZ1' : ∀ u ∈ Ioo t₁ γ, hardyZ u ≠ 0 := fun u hu => hZ1 u ⟨hu.1.le, hu.2⟩
  have hZ2' : ∀ u ∈ Ioo γ t₂, hardyZ u ≠ 0 := fun u hu => hZ2 u ⟨hu.1, hu.2.le⟩
  -- the sign of `Z` on each piece is the sign at the near end
  have hp₁ : (t₁ + γ) / 2 ∈ Ioo t₁ γ := ⟨by linarith, by linarith⟩
  have hp₂ : (γ + t₂) / 2 ∈ Ioo γ t₂ := ⟨by linarith, by linarith⟩
  have end1 : 0 < hardyZ t₁ * hardyZ ((t₁ + γ) / 2) := by
    have hne : ∀ u ∈ Icc t₁ ((t₁ + γ) / 2), hardyZ u ≠ 0 := fun u hu => hZ1 u ⟨hu.1, by linarith [hu.2]⟩
    rcases lt_or_gt_of_ne (mul_ne_zero (hne t₁ (left_mem_Icc.mpr hp₁.1.le)) (hZ1' _ hp₁)) with h | h
    · exfalso
      rcases lt_or_gt_of_ne (hne t₁ (left_mem_Icc.mpr hp₁.1.le)) with ha | ha
      · have hb : 0 < hardyZ ((t₁ + γ) / 2) := by by_contra hb; push_neg at hb; nlinarith
        obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hp₁.1.le continuous_hardyZ.continuousOn ⟨ha.le, hb.le⟩
        exact hne w hw hw0
      · have hb : hardyZ ((t₁ + γ) / 2) < 0 := by by_contra hb; push_neg at hb; nlinarith
        obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hp₁.1.le continuous_hardyZ.continuousOn ⟨hb.le, ha.le⟩
        exact hne w hw hw0
    · exact h
  have end2 : 0 < hardyZ ((γ + t₂) / 2) * hardyZ t₂ := by
    have hne : ∀ u ∈ Icc ((γ + t₂) / 2) t₂, hardyZ u ≠ 0 := fun u hu => hZ2 u ⟨by linarith [hu.1], hu.2⟩
    rcases lt_or_gt_of_ne (mul_ne_zero (hZ2' _ hp₂) (hne t₂ (right_mem_Icc.mpr hp₂.2.le))) with h | h
    · exfalso
      rcases lt_or_gt_of_ne (hZ2' _ hp₂) with ha | ha
      · have hb : 0 < hardyZ t₂ := by by_contra hb; push_neg at hb; nlinarith
        obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hp₂.2.le continuous_hardyZ.continuousOn ⟨ha.le, hb.le⟩
        exact hne w hw hw0
      · have hb : hardyZ t₂ < 0 := by by_contra hb; push_neg at hb; nlinarith
        obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hp₂.2.le continuous_hardyZ.continuousOn ⟨hb.le, ha.le⟩
        exact hne w hw hw0
    · exact h
  have hopp : hardyZ ((t₁ + γ) / 2) * hardyZ ((γ + t₂) / 2) < 0 := by
    have a := cc_sign_trans_neg hsign (by rw [mul_comm]; exact end2)
    have b := cc_sign_trans_neg (by rw [mul_comm]; exact a) end1
    rw [mul_comm]; exact b
  have hside := (cc_core h7 h1 h2 hZ1' hZ2' hcross).2 hopp
  have hθ1 := cc_theta_lt h7 h1
  have hθ2 := cc_theta_lt (by linarith) h2
  have hΦ : π < rsTheta t₂ - rsTheta t₁ := by rcases hside with h | h <;> linarith
  refine ⟨hΦ, fun h2π => ?_⟩
  unfold crossIndex
  exact mul_pos_of_neg_of_neg hsign (cc_sin_neg_of_mem hΦ h2π)

/-- **Index parity.** If `jπ < Φ < (j+1)π`, the index has the sign of `(-1)^j Z(t₁) Z(t₂)`: with `k` the number of
sign changes of `Z` in the window, `ε = (-1)^(k + j)`. -/
theorem crossIndex_parity {t₁ t₂ : ℝ} (j : ℕ) (h1 : j * π < rsTheta t₂ - rsTheta t₁)
    (h2 : rsTheta t₂ - rsTheta t₁ < (j + 1) * π) :
    (0 < hardyZ t₁ * hardyZ t₂ → 0 < (-1) ^ j * crossIndex t₁ t₂) ∧
    (hardyZ t₁ * hardyZ t₂ < 0 → (-1) ^ j * crossIndex t₁ t₂ < 0) := by
  have hs := sin_parity j h1 h2
  have e : (-1) ^ j * crossIndex t₁ t₂ = hardyZ t₁ * hardyZ t₂ * ((-1) ^ j * Real.sin (rsTheta t₂ - rsTheta t₁)) := by
    unfold crossIndex; ring
  rw [e]
  exact ⟨fun h => mul_pos h hs, fun h => mul_neg_of_neg_of_pos h hs⟩

/-- **The two crossings of a bridge have opposite indices.** Two crossings whose windows carry an even number of
sign changes (`Z(t₁) Z(t₂) > 0`), one inside the clock half-turn and one beyond it (`π < Φ < 2π`), have indices `+1`
and `-1`: they drift in opposite directions. -/
theorem bridge_indices_opposite {a₁ b₁ a₂ b₂ : ℝ} (hZ₁ : 0 < hardyZ a₁ * hardyZ b₁) (hZ₂ : 0 < hardyZ a₂ * hardyZ b₂)
    (hΦ₁ : 0 < rsTheta b₁ - rsTheta a₁) (hΦ₁' : rsTheta b₁ - rsTheta a₁ < π)
    (hΦ₂ : π < rsTheta b₂ - rsTheta a₂) (hΦ₂' : rsTheta b₂ - rsTheta a₂ < 2 * π) :
    0 < crossIndex a₁ b₁ ∧ crossIndex a₂ b₂ < 0 := by
  constructor
  · unfold crossIndex; exact mul_pos hZ₁ (Real.sin_pos_of_pos_of_lt_pi hΦ₁ hΦ₁')
  · unfold crossIndex; exact mul_neg_of_pos_of_neg hZ₂ (cc_sin_neg_of_mem hΦ₂ hΦ₂')

/-! ### Drift direction of critical crossings -/

lemma cc_window_crit {c : ℂ} {d : ℝ} (hline : c.re = 1 / 2) (h : windowZeta d c = 0) :
    ∫ u in (c.im - d)..(c.im + d), riemannZeta (1 / 2 + u * I) = 0 := by
  rw [windowZeta_eq, hline] at h
  simpa using h

/-- **Touchdown-free critical crossings move left.** A curve of window zeros through a critical crossing whose window
`[m - d, m + d]` (`m ≥ 7 + d`) carries no touchdown and spans less than a full clock turn moves left as `d` grows. -/
theorem critical_crossing_drifts_left {c : ℝ → ℂ} {c' : ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hc : HasDerivAt c c' d₀)
    (him : d₀ < |(c d₀).im|) (hzero : ∀ᶠ d in 𝓝 d₀, windowZeta d (c d) = 0) (hline : (c d₀).re = 1 / 2)
    (h7 : 7 ≤ (c d₀).im - d₀) (hZ : ∀ u ∈ Icc ((c d₀).im - d₀) ((c d₀).im + d₀), hardyZ u ≠ 0)
    (h2π : rsTheta ((c d₀).im + d₀) - rsTheta ((c d₀).im - d₀) < 2 * π) : c'.re < 0 := by
  have hcross := cc_window_crit hline hzero.self_of_nhds
  have hneg := (touchdownFree_crossing h7 (by linarith) hZ hcross).2 h2π
  have hdrift := critical_crossing_drift hd₀ hc him hzero hline
  rw [← crossIndex] at hdrift
  by_contra h
  push_neg at h
  have := mul_nonneg h (sq_nonneg ‖riemannZeta (c d₀ + d₀ * I) - riemannZeta (c d₀ - d₀ * I)‖)
  linarith

/-- **One-touchdown critical crossings move right.** -/
theorem critical_crossing_drifts_right {c : ℝ → ℂ} {c' : ℂ} {d₀ : ℝ} (hd₀ : 0 < d₀) (hc : HasDerivAt c c' d₀)
    (him : d₀ < |(c d₀).im|) (hzero : ∀ᶠ d in 𝓝 d₀, windowZeta d (c d) = 0) (hline : (c d₀).re = 1 / 2)
    {γ : ℝ} (h7 : 7 ≤ (c d₀).im - d₀) (h1 : (c d₀).im - d₀ < γ) (h2 : γ < (c d₀).im + d₀)
    (hZ1 : ∀ u ∈ Ico ((c d₀).im - d₀) γ, hardyZ u ≠ 0) (hZ2 : ∀ u ∈ Ioc γ ((c d₀).im + d₀), hardyZ u ≠ 0)
    (hsign : hardyZ ((c d₀).im - d₀) * hardyZ ((c d₀).im + d₀) < 0)
    (h2π : rsTheta ((c d₀).im + d₀) - rsTheta ((c d₀).im - d₀) < 2 * π) : 0 < c'.re := by
  have hcross := cc_window_crit hline hzero.self_of_nhds
  have hpos := (oneTouchdown_crossing h7 h1 h2 hZ1 hZ2 hsign hcross).2 h2π
  have hdrift := critical_crossing_drift hd₀ hc him hzero hline
  rw [← crossIndex] at hdrift
  by_contra h
  push_neg at h
  have := mul_nonpos_of_nonpos_of_nonneg h
    (sq_nonneg ‖riemannZeta (c d₀ + d₀ * I) - riemannZeta (c d₀ - d₀ * I)‖)
  linarith

/-! ### Between two crossings of a line, a tangency -/

/-- **Tangency between consecutive crossings.** If a curve of window zeros has the same real part at `d₁` and `d₂`,
then at some `d ∈ (d₁, d₂)` the two passages of its crossing are parallel: `Im(ζ(c - id) conj ζ(c + id)) = 0`. -/
theorem strand_tangency {c c' : ℝ → ℂ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (h12 : d₁ < d₂)
    (hc : ∀ d ∈ Icc d₁ d₂, HasDerivAt c (c' d) d) (him : ∀ d ∈ Icc d₁ d₂, d < |(c d).im|)
    (hzero : ∀ d ∈ Icc d₁ d₂, windowZeta d (c d) = 0) (hre : (c d₁).re = (c d₂).re) :
    ∃ d ∈ Ioo d₁ d₂, (riemannZeta (c d - d * I) * conj (riemannZeta (c d + d * I))).im = 0 := by
  have hcont : ContinuousOn (fun d => (c d).re) (Icc d₁ d₂) := fun d hd =>
    (Complex.continuous_re.continuousAt.comp (hc d hd).continuousAt).continuousWithinAt
  have hder : ∀ d ∈ Ioo d₁ d₂, HasDerivAt (fun d => (c d).re) (c' d).re d := by
    intro d hd
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt d (hc d (Ioo_subset_Icc_self hd))
    simpa using h
  obtain ⟨d, hd, hd0⟩ := exists_hasDerivAt_eq_zero h12 hcont hre hder
  refine ⟨d, hd, ?_⟩
  have hdI := Ioo_subset_Icc_self hd
  have hev : ∀ᶠ e in 𝓝 d, windowZeta e (c e) = 0 := by
    filter_upwards [Icc_mem_nhds hd.1 hd.2] with e he
    exact hzero e he
  have h := windowZero_drift_re (by linarith [hd.1]) (hc d hdI) (him d hdI) hev
  rw [hd0, zero_mul] at h
  linarith

end Generations
