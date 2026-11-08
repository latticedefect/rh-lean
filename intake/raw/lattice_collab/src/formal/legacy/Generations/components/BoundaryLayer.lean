import Mathlib

/-!
# The boundary layer of the ξ-wall: line data carry the wall into the strip

The wall `Re (ξ'/ξ) ≥ 0` on `Re s > 1/2` implies RH (`riemannHypothesis_of_xi_wall`); it is `0` on the line
(`re_xi_logDeriv_crit`) and positive far right (`re_xi_logDeriv_pos_far_right`). This file carries it off the
line by an exact first-order law, using data on the line only.

Write `Ξ(t) = ξ(1/2 + it)` (real) and `D(t) = Re (ξ'/ξ)'(1/2 + it)`, the σ-rate of the wall on the line.

* `xi_crit_im`, `xi_crit_deriv_re`, `xi_crit_deriv2_im`: on the line, `ξ` is real, `ξ'` imaginary, `ξ''` real.
* `hasDerivAt_Xi`, `hasDerivAt_XiD`: `Ξ' = -Im ξ'`, `Ξ'' = -Re ξ''`.
* `laguerreXi t = Ξ'(t)² - Ξ(t) Ξ''(t)` (the Laguerre expression of `Ξ`), and
  **`wallRate_eq`: `D(t) = (Ξ'² - Ξ Ξ'')/Ξ²`** off the zeros.
* `xi_wall_local`: near a non-zero point of the line, `Re (ξ'/ξ)(σ + it) = (σ - 1/2)(D(t₀) + small)`.
* `xi_wall_near_simple_zero`: near a simple zero on the line, the wall holds strictly on the right.
* **`xi_boundary_layer`**: if Ξ satisfies the strict Laguerre inequality `Ξ'² > Ξ Ξ''` on a height window
  `[a, b]` (at a zero this says the zero is simple), then for some `ε > 0` the wall holds strictly and `ξ ≠ 0`
  on `1/2 < σ < 1/2 + ε`, `t ∈ [a, b]`.
* **`zeta_zero_free_layer`**: then every zero of `ζ` with height in `[a, b]` is on the line or at distance
  `≥ ε` from it.
* **`laguerre_of_xi_wall`**: conversely, the wall forces `Ξ'² ≥ Ξ Ξ''` everywhere on the line.
-/

open Complex Real Set Filter Topology

namespace Generations

/-! ### ξ, ξ', ξ'' on the critical line -/

/-- `ξ'/ξ`. -/
noncomputable def xiLogDeriv (s : ℂ) : ℂ := deriv riemannXi s / riemannXi s

lemma bl_crit_mul (t : ℝ) :
    (1 / 2 + (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I - 1) = ((-(1 / 4) - t ^ 2 : ℝ) : ℂ) := by
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- `ξ(1/2 + it)` is real. -/
theorem xi_crit_im (t : ℝ) : (riemannXi (1 / 2 + (t : ℂ) * I)).im = 0 := by
  rw [riemannXi_eq (loop_crit_ne_zero t) (loop_crit_ne_one t), bl_crit_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, completedRiemannZeta_critical_real t]
  ring

lemma bl_analyticAt_xi (s : ℂ) : AnalyticAt ℂ riemannXi s := differentiable_riemannXi.analyticAt s

/-- `ξ'(1/2 + it)` is purely imaginary. -/
theorem xi_crit_deriv_re (t : ℝ) : (deriv riemannXi (1 / 2 + (t : ℂ) * I)).re = 0 := by
  have h := (bl_analyticAt_xi _).differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)
  have := loop_im_hasDerivAt_eq_zero (f := riemannXi ∘ fun t : ℝ => (1 / 2 + (t : ℂ) * I))
    (fun y => xi_crit_im y) h
  simpa using this

/-- `ξ''(1/2 + it)` is real. -/
theorem xi_crit_deriv2_im (t : ℝ) : (deriv (deriv riemannXi) (1 / 2 + (t : ℂ) * I)).im = 0 := by
  have h := ((bl_analyticAt_xi _).deriv.differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)).mul_const I
  have hreal : ∀ y : ℝ, ((deriv riemannXi ∘ fun t : ℝ => (1 / 2 + (t : ℂ) * I)) y * I).im = 0 := by
    intro y
    rw [Function.comp_apply, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    exact xi_crit_deriv_re y
  have := loop_im_hasDerivAt_eq_zero hreal h
  simpa [mul_assoc] using this

/-- **Boundary law** (for `ξ'/ξ`, at every point of the line): `Re (ξ'/ξ)(1/2 + it) = 0`. -/
theorem xiLogDeriv_crit_re (t : ℝ) : (xiLogDeriv (1 / 2 + (t : ℂ) * I)).re = 0 := by
  rw [xiLogDeriv, Complex.div_re, xi_crit_deriv_re, xi_crit_im]
  simp

/-! ### The real function Ξ and its Laguerre expression -/

/-- `Ξ(t) = ξ(1/2 + it)` (real). -/
noncomputable def Xi (t : ℝ) : ℝ := (riemannXi (1 / 2 + (t : ℂ) * I)).re

/-- `Ξ'(t) = -Im ξ'(1/2 + it)`. -/
noncomputable def XiD (t : ℝ) : ℝ := -(deriv riemannXi (1 / 2 + (t : ℂ) * I)).im

theorem hasDerivAt_Xi (t : ℝ) : HasDerivAt Xi (XiD t) t := by
  have h := (bl_analyticAt_xi _).differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have e1 : (⇑Complex.reCLM ∘ (riemannXi ∘ fun t : ℝ => (1 / 2 + (t : ℂ) * I))) = Xi := by
    funext y; simp [Xi]
  rw [e1] at h2
  convert h2 using 1
  simp [XiD]

theorem hasDerivAt_XiD (t : ℝ) :
    HasDerivAt XiD (-(deriv (deriv riemannXi) (1 / 2 + (t : ℂ) * I)).re) t := by
  have h := (bl_analyticAt_xi _).deriv.differentiableAt.hasDerivAt.comp t (loop_hasDerivAt_crit t)
  have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).neg
  have e1 : (-(⇑Complex.imCLM ∘ (deriv riemannXi ∘ fun t : ℝ => (1 / 2 + (t : ℂ) * I))) : ℝ → ℝ) = XiD := by
    funext y; simp [XiD]
  rw [e1] at h2
  convert h2 using 1
  simp

lemma deriv_Xi : deriv Xi = XiD := funext fun t => (hasDerivAt_Xi t).deriv

lemma deriv_deriv_Xi (t : ℝ) :
    deriv (deriv Xi) t = -(deriv (deriv riemannXi) (1 / 2 + (t : ℂ) * I)).re := by
  rw [deriv_Xi]; exact (hasDerivAt_XiD t).deriv

/-- **The Laguerre expression** `Ξ'(t)² - Ξ(t) Ξ''(t)`. -/
noncomputable def laguerreXi (t : ℝ) : ℝ := deriv Xi t ^ 2 - Xi t * deriv (deriv Xi) t

lemma laguerreXi_eq (t : ℝ) : laguerreXi t =
    (deriv riemannXi (1 / 2 + (t : ℂ) * I)).im ^ 2
      + (riemannXi (1 / 2 + (t : ℂ) * I)).re * (deriv (deriv riemannXi) (1 / 2 + (t : ℂ) * I)).re := by
  rw [laguerreXi, deriv_deriv_Xi, deriv_Xi, XiD, Xi]
  ring

lemma xi_crit_eq_zero_iff (t : ℝ) : riemannXi (1 / 2 + (t : ℂ) * I) = 0 ↔ Xi t = 0 := by
  constructor
  · intro h; unfold Xi; rw [h, Complex.zero_re]
  · intro h
    exact Complex.ext (by rw [Complex.zero_re]; exact h) (by rw [Complex.zero_im]; exact xi_crit_im t)

/-- **The wall's rate on the line is the Laguerre expression.** Off the zeros,
`Re (ξ'/ξ)'(1/2 + it) = (Ξ'² - Ξ Ξ'')/Ξ²`. -/
theorem wallRate_eq {t : ℝ} (hne : riemannXi (1 / 2 + (t : ℂ) * I) ≠ 0) :
    (deriv xiLogDeriv (1 / 2 + (t : ℂ) * I)).re = laguerreXi t / Xi t ^ 2 := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hd : HasDerivAt xiLogDeriv
      ((deriv (deriv riemannXi) s * riemannXi s - deriv riemannXi s * deriv riemannXi s) / riemannXi s ^ 2) s :=
    (bl_analyticAt_xi s).deriv.differentiableAt.hasDerivAt.div
      (bl_analyticAt_xi s).differentiableAt.hasDerivAt hne
  rw [hd.deriv, laguerreXi_eq]
  set a : ℝ := (riemannXi s).re
  set b : ℝ := (deriv riemannXi s).im
  set c : ℝ := (deriv (deriv riemannXi) s).re
  have ha : riemannXi s = (a : ℂ) :=
    Complex.ext (by simp [a]) (by rw [Complex.ofReal_im]; exact xi_crit_im t)
  have hb : deriv riemannXi s = (b : ℂ) * I :=
    Complex.ext (by rw [show ((b : ℂ) * I).re = 0 by simp]; exact xi_crit_deriv_re t) (by simp [b])
  have hc : deriv (deriv riemannXi) s = (c : ℂ) :=
    Complex.ext (by simp [c]) (by rw [Complex.ofReal_im]; exact xi_crit_deriv2_im t)
  have hXi : Xi t = a := rfl
  rw [hXi, ha, hb, hc]
  have hnum : (c : ℂ) * a - (b : ℂ) * I * ((b : ℂ) * I) = ((c * a + b ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [hnum, show ((c * a + b ^ 2 : ℝ) : ℂ) / (a : ℂ) ^ 2 = (((c * a + b ^ 2) / a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
  ring

/-! ### Carrying the wall off the line -/

lemma bl_dist_le (y t t₀ : ℝ) :
    dist (((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I) (1 / 2 + (t₀ : ℂ) * I) ≤ |y| + |t - t₀| := by
  rw [dist_eq_norm]
  have e : ((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I - (1 / 2 + (t₀ : ℂ) * I) = (y : ℂ) + ((t - t₀ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

lemma bl_point_zero (t : ℝ) : ((1 / 2 + 0 : ℝ) : ℂ) + (t : ℂ) * I = 1 / 2 + (t : ℂ) * I := by
  push_cast; ring

lemma bl_hasDerivAt_path (t y : ℝ) :
    HasDerivAt (fun y : ℝ => ((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I) 1 y := by
  have := (((hasDerivAt_id y).const_add (1 / 2 : ℝ)).ofReal_comp).add_const ((t : ℂ) * I)
  simpa using this

/-- Mean value theorem along a horizontal segment leaving the line at height `t`. -/
lemma bl_horizontal_mvt {F : ℂ → ℂ} {t x : ℝ} (hx : 0 < x)
    (hF : ∀ y ∈ Icc 0 x, DifferentiableAt ℂ F (((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I)) :
    ∃ c ∈ Ioo 0 x, (F (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I)).re - (F (1 / 2 + (t : ℂ) * I)).re
      = x * (deriv F (((1 / 2 + c : ℝ) : ℂ) + (t : ℂ) * I)).re := by
  set f : ℝ → ℝ := fun y => (F (((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I)).re with hf
  have hder : ∀ y ∈ Icc 0 x, HasDerivAt f (deriv F (((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I)).re y := by
    intro y hy
    have h := (hF y hy).hasDerivAt.comp y (bl_hasDerivAt_path t y)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h
    have e1 : (⇑Complex.reCLM ∘ (F ∘ fun y : ℝ => ((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I)) = f := by
      funext z; simp [f]
    rw [e1] at h2
    convert h2 using 1
    simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f
    (fun y => (deriv F (((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I)).re) hx
    (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
    (fun y hy => hder y (Ioo_subset_Icc_self hy))
  refine ⟨c, hc, ?_⟩
  have h0 : f 0 = (F (1 / 2 + (t : ℂ) * I)).re := by simp only [f]; rw [bl_point_zero]
  rw [sub_zero, eq_div_iff hx.ne'] at hcd
  show f x - _ = _
  rw [← h0]
  linarith

/-- **Local law of the wall off the line.** Near a non-zero point `1/2 + it₀` of the line,
`Re (ξ'/ξ)(1/2 + x + it) = x · (D(t₀) + O(η))` for every prescribed `η > 0`, and `ξ ≠ 0` there. -/
theorem xi_wall_local {t₀ : ℝ} (hne : riemannXi (1 / 2 + (t₀ : ℂ) * I) ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ t x : ℝ, |t - t₀| < ε → 0 < x → x < ε →
      riemannXi (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      |(xiLogDeriv (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I)).re
        - x * (deriv xiLogDeriv (1 / 2 + (t₀ : ℂ) * I)).re| ≤ η * x := by
  set s₀ : ℂ := 1 / 2 + (t₀ : ℂ) * I with hs₀
  have hG : AnalyticAt ℂ xiLogDeriv s₀ := (bl_analyticAt_xi s₀).deriv.div (bl_analyticAt_xi s₀) hne
  have h1 : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ xiLogDeriv s := hG.eventually_analyticAt
  have h2 : ∀ᶠ s in 𝓝 s₀, riemannXi s ≠ 0 := (bl_analyticAt_xi s₀).continuousAt.eventually_ne hne
  have h3 : ∀ᶠ s in 𝓝 s₀, ‖deriv xiLogDeriv s - deriv xiLogDeriv s₀‖ < η := by
    have hc : ContinuousAt (deriv xiLogDeriv) s₀ := hG.deriv.continuousAt
    filter_upwards [hc.tendsto.eventually (Metric.ball_mem_nhds _ hη)] with s hs
    rwa [dist_eq_norm] at hs
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  refine ⟨r / 2, by positivity, fun t x ht hx0 hx => ?_⟩
  have hmem : ∀ y ∈ Icc 0 x, dist (((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I) s₀ < r := by
    intro y hy
    have := bl_dist_le y t t₀
    rw [abs_of_nonneg hy.1] at this
    linarith [hy.2]
  refine ⟨(hball (hmem x ⟨hx0.le, le_rfl⟩)).2.1, ?_⟩
  obtain ⟨c, hc, hmvt⟩ := bl_horizontal_mvt hx0 (fun y hy => (hball (hmem y hy)).1.differentiableAt)
  rw [xiLogDeriv_crit_re, sub_zero] at hmvt
  rw [hmvt, ← mul_sub, abs_mul, abs_of_pos hx0, mul_comm η x]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  have hcd := (hball (hmem c (Ioo_subset_Icc_self hc))).2.2
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hcd.le

/-- **Positive rate carries the wall.** If `D(t₀) > 0` at a non-zero point of the line, the wall holds
strictly (and `ξ ≠ 0`) on a box `0 < σ - 1/2 < ε`, `|t - t₀| < ε`. -/
theorem xi_wall_near_line {t₀ : ℝ} (hne : riemannXi (1 / 2 + (t₀ : ℂ) * I) ≠ 0)
    (hD : 0 < (deriv xiLogDeriv (1 / 2 + (t₀ : ℂ) * I)).re) :
    ∃ ε > 0, ∀ t x : ℝ, |t - t₀| < ε → 0 < x → x < ε →
      riemannXi (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      0 < (xiLogDeriv (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I)).re := by
  obtain ⟨ε, hε, h⟩ := xi_wall_local hne (half_pos hD)
  refine ⟨ε, hε, fun t x ht hx0 hx => ?_⟩
  obtain ⟨hne', hb⟩ := h t x ht hx0 hx
  refine ⟨hne', ?_⟩
  have := (abs_le.mp hb).1
  nlinarith

lemma bl_inv_re (x u : ℝ) : (1 / ((x : ℂ) + (u : ℂ) * I)).re = x / (x ^ 2 + u ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp
  ring

/-- **Simple zeros on the line are wall-safe.** At a simple zero `1/2 + iγ` of `ξ`, the wall holds strictly
(and `ξ ≠ 0`) on a box to its right. -/
theorem xi_wall_near_simple_zero {γ : ℝ} (hz : riemannXi (1 / 2 + (γ : ℂ) * I) = 0)
    (hd : deriv riemannXi (1 / 2 + (γ : ℂ) * I) ≠ 0) :
    ∃ ε > 0, ∀ t x : ℝ, |t - γ| < ε → 0 < x → x < ε →
      riemannXi (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      0 < (xiLogDeriv (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I)).re := by
  set ρ : ℂ := 1 / 2 + (γ : ℂ) * I with hρ
  set q : ℂ → ℂ := dslope riemannXi ρ with hqdef
  have hqd : Differentiable ℂ q := by
    have := (differentiableOn_dslope (s := Set.univ) (c := ρ) Filter.univ_mem).mpr
      differentiable_riemannXi.differentiableOn
    exact differentiableOn_univ.mp this
  have hxi : ∀ s, riemannXi s = (s - ρ) * q s := by
    intro s
    have := sub_smul_dslope riemannXi ρ s
    rw [hz, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hq0 : q ρ ≠ 0 := by rw [hqdef, dslope_same]; exact hd
  have hderiv : ∀ s, deriv riemannXi s = q s + (s - ρ) * deriv q s := by
    intro s
    have e : riemannXi = fun z => (z - ρ) * q z := funext hxi
    rw [e, (((hasDerivAt_id' s).sub_const ρ).fun_mul (hqd s).hasDerivAt).deriv]
    ring
  set h : ℂ → ℂ := fun s => deriv q s / q s with hhdef
  have hGh : ∀ s, s ≠ ρ → q s ≠ 0 → xiLogDeriv s = 1 / (s - ρ) + h s := by
    intro s hs hqs
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr hs
    rw [xiLogDeriv, hderiv, hxi, hhdef]
    field_simp
  have hqa : AnalyticAt ℂ q ρ := hqd.analyticAt ρ
  have hha : AnalyticAt ℂ h ρ := hqa.deriv.div hqa hq0
  have e1 : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ h s := hha.eventually_analyticAt
  have e2 : ∀ᶠ s in 𝓝 ρ, q s ≠ 0 := hqa.continuousAt.eventually_ne hq0
  have e3 : ∀ᶠ s in 𝓝 ρ, ‖deriv h s - deriv h ρ‖ < 1 := by
    filter_upwards [hha.deriv.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ one_pos)] with s hs
    rwa [dist_eq_norm] at hs
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and e3))
  set C : ℝ := ‖deriv h ρ‖ + 1 with hC
  have hCpos : 0 < C := by positivity
  -- `Re h = 0` on the line near `ρ`
  have hline' : ∀ t : ℝ, |t - γ| < r → t ≠ γ → (h (1 / 2 + (t : ℂ) * I)).re = 0 := by
    intro t ht htγ
    have hd' : dist (1 / 2 + (t : ℂ) * I) ρ < r := by
      have := bl_dist_le 0 t γ
      rw [bl_point_zero, abs_zero, zero_add] at this
      exact lt_of_le_of_lt this ht
    have hsne : (1 / 2 + (t : ℂ) * I) ≠ ρ := by
      intro he; apply htγ; have := congrArg Complex.im he; simpa [hρ] using this
    have := hGh _ hsne (hball hd').2.1
    have hre := xiLogDeriv_crit_re t
    rw [this, Complex.add_re] at hre
    have e : (1 / 2 + (t : ℂ) * I) - ρ = ((0 : ℝ) : ℂ) + ((t - γ : ℝ) : ℂ) * I := by
      rw [hρ]; push_cast; ring
    rw [e, bl_inv_re] at hre
    simpa using hre
  have hline : ∀ t : ℝ, |t - γ| < r → (h (1 / 2 + (t : ℂ) * I)).re = 0 := by
    intro t ht
    rcases eq_or_ne t γ with rfl | htγ
    · set φ : ℝ → ℝ := fun u => (h (1 / 2 + (u : ℂ) * I)).re with hφ
      have hcont : ContinuousAt φ t := by
        have hp : ContinuousAt (fun u : ℝ => (1 / 2 + (u : ℂ) * I)) t := by fun_prop
        exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := h) hha.continuousAt hp)
      have hev : ∀ᶠ u in 𝓝[≠] t, (0 : ℝ) = φ u := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hr), self_mem_nhdsWithin] with u hu hu'
        rw [Metric.mem_ball, Real.dist_eq] at hu
        exact (hline' u hu hu').symm
      have hA : Tendsto φ (𝓝[≠] t) (𝓝 (φ t)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hB : Tendsto φ (𝓝[≠] t) (𝓝 0) := tendsto_const_nhds.congr' hev
      exact tendsto_nhds_unique hA hB
    · exact hline' t ht htγ
  set ε : ℝ := min (min (r / 2) 1) (1 / (2 * (C + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) one_pos) (by positivity)
  have hεr : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεC : ε ≤ 1 / (2 * (C + 1)) := min_le_right _ _
  refine ⟨ε, hε0, fun t x ht hx0 hx => ?_⟩
  have hmem : ∀ y ∈ Icc 0 x, dist (((1 / 2 + y : ℝ) : ℂ) + (t : ℂ) * I) ρ < r := by
    intro y hy
    have := bl_dist_le y t γ
    rw [abs_of_nonneg hy.1] at this
    linarith [hy.2]
  set s : ℂ := ((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I with hsdef
  have hsρ : s ≠ ρ := by
    intro he; have := congrArg Complex.re he; simp [hsdef, hρ] at this; linarith
  have hqs : q s ≠ 0 := (hball (hmem x ⟨hx0.le, le_rfl⟩)).2.1
  have hxis : riemannXi s ≠ 0 := by rw [hxi]; exact mul_ne_zero (sub_ne_zero.mpr hsρ) hqs
  refine ⟨hxis, ?_⟩
  rw [hGh s hsρ hqs, Complex.add_re]
  have e : s - ρ = (x : ℂ) + ((t - γ : ℝ) : ℂ) * I := by rw [hsdef, hρ]; push_cast; ring
  rw [e, bl_inv_re]
  -- `Re h(s) ≥ -C x`
  obtain ⟨c, hc, hmvt⟩ := bl_horizontal_mvt hx0 (fun y hy => (hball (hmem y hy)).1.differentiableAt)
    (F := h) (t := t)
  rw [hline t (by linarith), sub_zero] at hmvt
  have hcb := (hball (hmem c (Ioo_subset_Icc_self hc))).2.2
  have hderb : |(deriv h (((1 / 2 + c : ℝ) : ℂ) + (t : ℂ) * I)).re| ≤ C := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have := norm_sub_norm_le (deriv h (((1 / 2 + c : ℝ) : ℂ) + (t : ℂ) * I)) (deriv h ρ)
    rw [hC]; linarith
  have hhs : -(C * x) ≤ (h s).re := by
    rw [hsdef, hmvt]
    have := (abs_le.mp hderb).1
    nlinarith
  -- the pole term dominates
  set u : ℝ := t - γ
  have hu : |u| < ε := ht
  have hsq : x ^ 2 + u ^ 2 < 1 / (C + 1) := by
    have hx2 : x ^ 2 < ε ^ 2 := by nlinarith
    have hu2 : u ^ 2 < ε ^ 2 := by
      have := sq_abs u; nlinarith [abs_nonneg u]
    have hε2 : 2 * ε ^ 2 ≤ 1 / (C + 1) := by
      have h1 : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε0.le
      have h2 : 2 * ε ≤ 1 / (C + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hεC (by positivity : (0 : ℝ) ≤ 2 * (C + 1))
        rw [mul_one_div_cancel (by positivity)] at this
        nlinarith
      nlinarith
    linarith
  have hpos : 0 < x ^ 2 + u ^ 2 := by positivity
  have hpole : x * (C + 1) < x / (x ^ 2 + u ^ 2) := by
    rw [lt_div_iff₀ hpos]
    have h1 := mul_lt_mul_of_pos_left hsq (by positivity : 0 < x * (C + 1))
    have h2 : x * (C + 1) * (1 / (C + 1)) = x := by field_simp
    linarith
  nlinarith

/-! ### The window: strict Laguerre on the line gives a zero-free boundary layer -/

/-- The local statement at one height, from strict Laguerre there. -/
lemma xi_wall_local_of_laguerre {t₀ : ℝ} (hL : 0 < laguerreXi t₀) :
    ∃ ε > 0, ∀ t x : ℝ, |t - t₀| < ε → 0 < x → x < ε →
      riemannXi (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      0 < (xiLogDeriv (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I)).re := by
  by_cases hz : riemannXi (1 / 2 + (t₀ : ℂ) * I) = 0
  · have hre : (riemannXi (1 / 2 + (t₀ : ℂ) * I)).re = 0 := by rw [hz, Complex.zero_re]
    rw [laguerreXi_eq, hre, zero_mul, add_zero] at hL
    have hd : deriv riemannXi (1 / 2 + (t₀ : ℂ) * I) ≠ 0 := by
      intro h; rw [h, Complex.zero_im] at hL; simp at hL
    exact xi_wall_near_simple_zero hz hd
  · have hXi : Xi t₀ ≠ 0 := fun h => hz ((xi_crit_eq_zero_iff t₀).mpr h)
    have hD : 0 < (deriv xiLogDeriv (1 / 2 + (t₀ : ℂ) * I)).re := by
      rw [wallRate_eq hz]; exact div_pos hL (by positivity)
    exact xi_wall_near_line hz hD

/-- **THE BOUNDARY LAYER.** If `Ξ` satisfies the strict Laguerre inequality `Ξ'(t)² > Ξ(t)Ξ''(t)` on a height
window `[a, b]` (at a zero of `Ξ` this says the zero is simple), then for some `ε > 0`, on
`1/2 < σ < 1/2 + ε`, `t ∈ [a, b]`, `ξ ≠ 0` and the wall `Re (ξ'/ξ) > 0` holds. Line data only. -/
theorem xi_boundary_layer {a b : ℝ} (hL : ∀ t ∈ Icc a b, 0 < laguerreXi t) :
    ∃ ε > 0, ∀ t ∈ Icc a b, ∀ σ : ℝ, 1 / 2 < σ → σ < 1 / 2 + ε →
      riemannXi ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧ 0 < (xiLogDeriv ((σ : ℂ) + (t : ℂ) * I)).re := by
  set P : ℝ → ℝ → Prop := fun x t => 0 < x →
    riemannXi (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      0 < (xiLogDeriv (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I)).re with hP
  have hloc : ∀ t₀ ∈ Icc a b, ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), t₀), P z.1 z.2 := by
    intro t₀ ht₀
    obtain ⟨ε, hε, h⟩ := xi_wall_local_of_laguerre (hL t₀ ht₀)
    have hmem : Ioo (-ε) ε ×ˢ Ioo (t₀ - ε) (t₀ + ε) ∈ 𝓝 ((0 : ℝ), t₀) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith) hε) (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hmem] with z hz hz0
    obtain ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩ := hz
    exact h z.2 z.1 (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩) hz0 h2
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually hloc
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun t ht σ hσ1 hσ2 => ?_⟩
  have hx : dist (σ - 1 / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have := hall hx t ht (by linarith)
  have e : ((1 / 2 + (σ - 1 / 2) : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
  rwa [e] at this

/-- **Zero-free layer for ζ.** Under strict Laguerre on `[a, b]`, every zero of `ζ` in the critical strip
with height in `[a, b]` lies on the critical line or at distance `≥ ε` from it (on both sides). -/
theorem zeta_zero_free_layer {a b : ℝ} (hL : ∀ t ∈ Icc a b, 0 < laguerreXi t) :
    ∃ ε > 0, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ∈ Icc a b →
      ρ.re = 1 / 2 ∨ ε ≤ |ρ.re - 1 / 2| := by
  obtain ⟨ε, hε, h⟩ := xi_boundary_layer hL
  refine ⟨ε, hε, fun ρ hz h0 h1 him => ?_⟩
  -- a zero right of the line inside the layer is impossible
  have key : ∀ w : ℂ, riemannZeta w = 0 → w.im ∈ Icc a b → 1 / 2 < w.re → w.re < 1 / 2 + ε → False := by
    intro w hw hwim hw1 hw2
    have hw0 : w ≠ 0 := by intro e; rw [e] at hw1; simp at hw1; linarith
    have hwre : 0 < w.re := by linarith
    have hw1' : w ≠ 1 := by
      intro e; rw [e] at hw; exact riemannZeta_ne_zero_of_one_le_re (by simp) hw
    have hxi : riemannXi w = 0 := by
      rw [riemannXi_eq hw0 hw1', completed_eq_Gammaℝ_mul hwre, hw]; ring
    have hw' : w = ((w.re : ℝ) : ℂ) + ((w.im : ℝ) : ℂ) * I := (Complex.re_add_im w).symm
    have := (h w.im hwim w.re hw1 hw2).1
    rw [← hw'] at this
    exact this hxi
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, hlt⟩ := hcon
  rcases lt_or_gt_of_ne hne with hl | hr
  · -- mirror to the right
    have hm := zero_mirror hz h0 h1
    refine key _ hm (by simpa using him) (by simp; linarith) ?_
    simp
    rw [abs_sub_comm, abs_of_pos (by linarith)] at hlt
    linarith
  · rw [abs_of_pos (by linarith)] at hlt
    exact key ρ hz him hr (by linarith)

/-- **The wall forces Laguerre.** If `Re (ξ'/ξ) ≥ 0` wherever `ξ ≠ 0` right of the line, then
`Ξ'(t)² ≥ Ξ(t)Ξ''(t)` at every height. -/
theorem laguerre_of_xi_wall
    (hwall : ∀ s : ℂ, 1 / 2 < s.re → riemannXi s ≠ 0 → 0 ≤ (deriv riemannXi s / riemannXi s).re)
    (t : ℝ) : 0 ≤ laguerreXi t := by
  by_cases hz : riemannXi (1 / 2 + (t : ℂ) * I) = 0
  · have hre : (riemannXi (1 / 2 + (t : ℂ) * I)).re = 0 := by rw [hz, Complex.zero_re]
    rw [laguerreXi_eq, hre, zero_mul, add_zero]
    positivity
  · by_contra hneg
    push_neg at hneg
    have hXi : Xi t ≠ 0 := fun h => hz ((xi_crit_eq_zero_iff t).mpr h)
    set D : ℝ := (deriv xiLogDeriv (1 / 2 + (t : ℂ) * I)).re with hDdef
    have hD : D < 0 := by
      rw [hDdef, wallRate_eq hz]; exact div_neg_of_neg_of_pos hneg (by positivity)
    obtain ⟨ε, hε, hloc⟩ := xi_wall_local hz (η := -D / 2) (by linarith)
    obtain ⟨hne, hb⟩ := hloc t (ε / 2) (by simp; exact hε) (by positivity) (by linarith)
    have hup := (abs_le.mp hb).2
    have hw := hwall _ (by simp; linarith) hne
    have : (xiLogDeriv (((1 / 2 + ε / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re < 0 := by nlinarith
    exact absurd hw (not_le.mpr this)

end Generations
