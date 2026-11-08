import Mathlib

/-!
# The lens half of the phase–charge identity (2026-10-28)

`PhaseCharge.lean` proves that each Euler factor's phase on the critical line is the strip average (kernel
`K = (π/2) sech²(πx)`) of its Clausen charge on the pole line. This file does the same for the lens, ζ's
archimedean factor. The lens is a sum of archimedean ATOMS, one per pole of `Γ_ℝ` at `s = -2j`. These sit at height
0 and at distance `d = 2j + 1/2` from the critical line.

* Kernel moments: `K` is even (`stripKernel_neg`), `K(x) ≤ 2π e^{-2π|x|}` (`stripKernel_le_exp`),
  `K(x)(|x|+1) ≤ 2π/(1+x²)`, and `∫ K(t-u) u du = t` (`integral_stripKernel_sub_mul`).
* **`laplace_sin_div`**: `∫_0^∞ e^{-dω} sin(ωt)/ω dω = arctan(t/d)` for `d > 0`. It is proved by
  differentiating under the integral sign; the cosine integral comes from Mathlib's complex exponential integral.
* `atomWeight d ω = (e^{-(d-1/2)ω} - e^{-(d+1/2)ω})/ω²` and `atomCharge d u = ∫_0^∞ atomWeight d ω · sin(ωu) dω`.
  This is the atom's integrated pole-line charge, written as a superposition of tones.
  - `atomWeight_mul_stripMult`: `atomWeight d ω · m(ω) = e^{-dω}/ω`, where `m` is the strip multiplier.
  - Numerically the charge equals `(F_{d+1/2}(u) - F_{d-1/2}(u))/2` with `F_c(u) = u log(c²+u²) - 2u + 2c arctan(u/c)`
    (V77 `atomcheck.py`). That closed form is not proved here.
* **`atom_phase_eq_strip`**: for `d ≥ 1/2`, `∫ K(t-u) a_d(u) du = arctan(t/d)`. Each atom's phase is the strip
  average of its own charge. The proof is Fubini, then the transfer law (`stripKernel_transfer_sin`), then the
  Laplace integral.
* `lensCharge n u = (u/2) log n - Σ_{j ≤ n} a_{2j+1/2}(u) - (u/2) log π`.
* **`thetaSeq_eq_strip`**: Euler's approximant of the Riemann–Siegel theta is the strip average of the lens charge,
  `thetaSeq n t = ∫ K(t-u) Λ_n(u) du`. `tendsto_strip_lensCharge`: these averages tend to `θ(t) = rsTheta t`.
* **`thetaSeq_sub_primePhase_eq_strip`**: the full phase–charge identity at finite depth,
  `thetaSeq n t - primePhase X t = ∫ K(t-u) [Λ_n(u) - Σ_{p ≤ X} A_{log p}(u)] du`.
  **`tendsto_strip_phaseCharge`**: as `n → ∞` these averages tend to ζ's sieve phase `Φ_X(t) = zetaSievePhase X t`.
-/

open MeasureTheory Set

namespace Generations

/-! ### Kernel moments -/

lemma stripKernel_neg (x : ℝ) : stripKernel (-x) = stripKernel x := by
  unfold stripKernel
  rw [show -(2 * Real.pi * -x) = 2 * Real.pi * x by ring]
  have hA : 0 < Real.exp (2 * Real.pi * x) := Real.exp_pos _
  have hinv : Real.exp (-(2 * Real.pi * x)) = (Real.exp (2 * Real.pi * x))⁻¹ := Real.exp_neg _
  rw [hinv]
  field_simp
  ring

lemma stripKernel_le_exp (x : ℝ) : stripKernel x ≤ 2 * Real.pi * Real.exp (-(2 * Real.pi * |x|)) := by
  have key : ∀ y : ℝ, 0 ≤ y → stripKernel y ≤ 2 * Real.pi * Real.exp (-(2 * Real.pi * y)) := by
    intro y _
    unfold stripKernel
    have hE : 0 < Real.exp (-(2 * Real.pi * y)) := Real.exp_pos _
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (1 + Real.exp (-(2 * Real.pi * y))) ^ 2 := by nlinarith
    have hp : 0 < 2 * Real.pi * Real.exp (-(2 * Real.pi * y)) := by positivity
    nlinarith
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact key x hx
  · rw [abs_of_neg hx, ← stripKernel_neg]; exact key (-x) (by linarith)

lemma one_add_mul_one_add_sq_le_exp {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) * (1 + y ^ 2) ≤ Real.exp (2 * Real.pi * y) := by
  have h1 : (1 + y) * (1 + y ^ 2) ≤ (1 + y) ^ 3 := by nlinarith
  have h2 : (1 + y) ^ 3 ≤ Real.exp y ^ 3 := by
    have := Real.add_one_le_exp y
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h3 : Real.exp y ^ 3 = Real.exp (3 * y) := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (3 * y) ≤ Real.exp (2 * Real.pi * y) := by
    apply Real.exp_le_exp.mpr; nlinarith [Real.pi_gt_three]
  linarith

lemma stripKernel_mul_abs_add_one_le (x : ℝ) :
    stripKernel x * (|x| + 1) ≤ 2 * Real.pi * (1 + x ^ 2)⁻¹ := by
  have hK := stripKernel_le_exp x
  have hb := one_add_mul_one_add_sq_le_exp (abs_nonneg x)
  rw [sq_abs] at hb
  have hE : 0 < Real.exp (2 * Real.pi * |x|) := Real.exp_pos _
  have hinv : Real.exp (-(2 * Real.pi * |x|)) = (Real.exp (2 * Real.pi * |x|))⁻¹ := Real.exp_neg _
  rw [hinv] at hK
  have h1 : stripKernel x * (|x| + 1) ≤ 2 * Real.pi * (Real.exp (2 * Real.pi * |x|))⁻¹ * (|x| + 1) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have h2 : 2 * Real.pi * (Real.exp (2 * Real.pi * |x|))⁻¹ * (|x| + 1) ≤ 2 * Real.pi * (1 + x ^ 2)⁻¹ := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [inv_mul_eq_div, div_le_iff₀ hE]
    rw [show (1 + x ^ 2)⁻¹ * Real.exp (2 * Real.pi * |x|) = Real.exp (2 * Real.pi * |x|) / (1 + x ^ 2) by
      ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg x]
  linarith

lemma integrable_stripKernel_mul_abs_add_one :
    Integrable (fun x : ℝ => stripKernel x * (|x| + 1)) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * Real.pi)) ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · have := continuous_stripKernel
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (mul_nonneg (stripKernel_pos x).le (by positivity))]
    exact stripKernel_mul_abs_add_one_le x

lemma integrable_stripKernel_mul_self : Integrable (fun x : ℝ => stripKernel x * x) := by
  refine Integrable.mono' integrable_stripKernel_mul_abs_add_one ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · have := continuous_stripKernel
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stripKernel_pos x)]
    exact mul_le_mul_of_nonneg_left (by linarith) (stripKernel_pos x).le

/-- The kernel is centred: `∫ K(x) x dx = 0`. -/
lemma integral_stripKernel_mul_self : ∫ x : ℝ, stripKernel x * x = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => stripKernel x * x) volume
  simp only [stripKernel_neg, mul_neg, integral_neg] at h
  linarith

/-- The strip average of the identity is the identity: `∫ K(t - u) u du = t`. -/
lemma integral_stripKernel_sub_mul (t : ℝ) : ∫ u : ℝ, stripKernel (t - u) * u = t := by
  have h := integral_sub_left_eq_self (fun x : ℝ => stripKernel x * (t - x)) volume t
  simp only [sub_sub_cancel] at h
  rw [h]
  have e : (fun x : ℝ => stripKernel x * (t - x)) = fun x => t * stripKernel x - stripKernel x * x := by
    funext x; ring
  rw [e, integral_sub (integrable_stripKernel.const_mul t) integrable_stripKernel_mul_self,
    integral_const_mul, integral_stripKernel, integral_stripKernel_mul_self]
  ring

/-! ### The Laplace integral -/

lemma integral_exp_mul_cos_Ioi {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∫ ω in Ioi (0 : ℝ), Real.exp (-(d * ω)) * Real.cos (ω * t) = d / (d ^ 2 + t ^ 2) := by
  set a : ℂ := -(d : ℂ) + t * Complex.I with ha
  have hre : a.re < 0 := by simp [ha]; linarith
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have hval := integral_exp_mul_complex_Ioi hre 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hval
  have h := congrArg Complex.re hval
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint] at h
  simp only [Complex.reCLM_apply] at h
  have e : ∀ ω : ℝ, (Complex.exp (a * ω)).re = Real.exp (-(d * ω)) * Real.cos (ω * t) := by
    intro ω
    rw [Complex.exp_re]
    simp [ha]
    ring_nf
  simp_rw [e] at h
  rw [h, ha]
  have hd2 : (d : ℝ) ^ 2 + t ^ 2 ≠ 0 := by positivity
  simp [Complex.div_re, Complex.normSq]
  field_simp

lemma hasDerivAt_sin_mul_div {ω : ℝ} (hω : ω ≠ 0) (c t : ℝ) :
    HasDerivAt (fun t => c * Real.sin (ω * t) / ω) (c * Real.cos (ω * t)) t := by
  have h := ((((hasDerivAt_id t).const_mul ω).sin).const_mul c).div_const ω
  convert h using 1
  simp only [id]; field_simp

/-- **The Laplace integral.** `∫_0^∞ e^{-dω} sin(ωt)/ω dω = arctan(t/d)` for `d > 0`. -/
theorem laplace_sin_div {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∫ ω in Ioi (0 : ℝ), Real.exp (-(d * ω)) * Real.sin (ω * t) / ω = Real.arctan (t / d) := by
  set L : ℝ → ℝ := fun t => ∫ ω in Ioi (0 : ℝ), Real.exp (-(d * ω)) * Real.sin (ω * t) / ω with hL
  have hb : IntegrableOn (fun ω : ℝ => Real.exp (-(d * ω))) (Ioi 0) := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hd
  have hderiv : ∀ t₀ : ℝ, HasDerivAt L (d / (d ^ 2 + t₀ ^ 2)) t₀ := by
    intro t₀
    have hFint : Integrable (fun ω : ℝ => Real.exp (-(d * ω)) * Real.sin (ω * t₀) / ω)
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine Integrable.mono' (hb.const_mul |t₀|) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ω (hω : 0 < ω) => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hω,
        div_le_iff₀ hω]
      have hs : |Real.sin (ω * t₀)| ≤ |ω * t₀| := Real.abs_sin_le_abs
      rw [abs_mul, abs_of_pos hω] at hs
      have := Real.exp_pos (-(d * ω))
      nlinarith
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun t ω => Real.exp (-(d * ω)) * Real.sin (ω * t) / ω)
      (F' := fun t ω => Real.exp (-(d * ω)) * Real.cos (ω * t))
      (x₀ := t₀) (s := univ) (bound := fun ω => Real.exp (-(d * ω)))
      Filter.univ_mem (Filter.Eventually.of_forall fun t => Measurable.aestronglyMeasurable (by fun_prop))
      hFint (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ω t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      hb
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ω (hω : 0 < ω) t _ =>
        hasDerivAt_sin_mul_div hω.ne' _ t)
    rw [integral_exp_mul_cos_Ioi hd] at hmain
    exact hmain.2
  have hA : ∀ t₀ : ℝ, HasDerivAt (fun t => Real.arctan (t / d)) (d / (d ^ 2 + t₀ ^ 2)) t₀ := by
    intro t₀
    have h := ((hasDerivAt_id t₀).div_const d).arctan
    convert h using 1
    simp only [id]
    field_simp
  set D : ℝ → ℝ := fun t => L t - Real.arctan (t / d) with hD
  have hDd : ∀ t₀, HasDerivAt D 0 t₀ := fun t₀ => by
    simpa using (hderiv t₀).sub (hA t₀)
  have hconst := is_const_of_deriv_eq_zero (fun t₀ => (hDd t₀).differentiableAt)
    (fun t₀ => (hDd t₀).deriv) t 0
  have hD0 : D 0 = 0 := by simp [hD, hL]
  have : L t - Real.arctan (t / d) = 0 := by rw [← hD0]; exact hconst
  linarith

/-! ### One archimedean atom -/

/-- The frequency weight of one archimedean atom at distance `d` from the critical line:
`(e^{-(d-1/2)ω} - e^{-(d+1/2)ω})/ω²`. -/
noncomputable def atomWeight (d ω : ℝ) : ℝ :=
  (Real.exp (-((d - 1 / 2) * ω)) - Real.exp (-((d + 1 / 2) * ω))) / ω ^ 2

/-- The integrated pole-line charge of one archimedean atom (a pole of `Γ_ℝ` at distance `d` from the
critical line), written as a superposition of tones: `a_d(u) = ∫_0^∞ atomWeight d ω · sin(ωu) dω`. -/
noncomputable def atomCharge (d u : ℝ) : ℝ := ∫ ω in Ioi (0 : ℝ), atomWeight d ω * Real.sin (ω * u)

lemma measurable_atomWeight (d : ℝ) : Measurable (atomWeight d) := by
  unfold atomWeight; fun_prop

lemma atomWeight_mul_stripMult (d : ℝ) {ω : ℝ} (hω : 0 < ω) :
    atomWeight d ω * stripMult ω = Real.exp (-(d * ω)) / ω := by
  unfold atomWeight stripMult
  set A := Real.exp (ω / 2) with hA
  have hA1 : 1 < A := by rw [hA]; exact Real.one_lt_exp_iff.mpr (by linarith)
  have hA0 : 0 < A := by linarith
  have e1 : Real.exp (-((d - 1 / 2) * ω)) = Real.exp (-(d * ω)) * A := by
    rw [hA, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-((d + 1 / 2) * ω)) = Real.exp (-(d * ω)) * A⁻¹ := by
    rw [hA, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have e3 : Real.sinh (ω / 2) = (A - A⁻¹) / 2 := by rw [Real.sinh_eq, hA, Real.exp_neg]
  have hne : A - A⁻¹ ≠ 0 := by
    have : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
    linarith
  have hne3 : A ^ 2 - 1 ≠ 0 := by nlinarith
  rw [e1, e2, e3]
  field_simp

lemma atomWeight_bounds {d : ℝ} (hd : 1 / 2 ≤ d) {ω : ℝ} (hω : 0 < ω) :
    0 ≤ atomWeight d ω ∧ atomWeight d ω * ω ≤ 1 ∧ atomWeight d ω * ω ^ 2 ≤ 1 := by
  unfold atomWeight
  set a := d - 1 / 2 with ha
  have ha0 : 0 ≤ a := by linarith
  have e : Real.exp (-((d + 1 / 2) * ω)) = Real.exp (-(a * ω)) * Real.exp (-ω) := by
    rw [← Real.exp_add]; congr 1; rw [ha]; ring
  rw [e]
  have hE : 0 < Real.exp (-(a * ω)) := Real.exp_pos _
  have hE1 : Real.exp (-(a * ω)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hF : Real.exp (-ω) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hF2 : 1 - ω ≤ Real.exp (-ω) := by linarith [Real.add_one_le_exp (-ω)]
  have hN0 : 0 ≤ Real.exp (-(a * ω)) - Real.exp (-(a * ω)) * Real.exp (-ω) := by nlinarith
  have hN1 : Real.exp (-(a * ω)) - Real.exp (-(a * ω)) * Real.exp (-ω) ≤ 1 := by nlinarith [Real.exp_pos (-ω)]
  have hNω : Real.exp (-(a * ω)) - Real.exp (-(a * ω)) * Real.exp (-ω) ≤ ω := by nlinarith
  have hω2 : 0 < ω ^ 2 := by positivity
  refine ⟨div_nonneg hN0 hω2.le, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_one hω2]; nlinarith
  · rw [div_mul_cancel₀ _ hω2.ne']; exact hN1

/-- The frequency envelope `min 1 ω⁻²`, integrable on `(0, ∞)`. -/
lemma integrableOn_min_one_inv_sq : IntegrableOn (fun ω : ℝ => min 1 (ω ^ 2)⁻¹) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun ω _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
    exact min_le_left _ _
  · have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) one_pos
    refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun ω (hω : 1 < ω) => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
    have : (ω ^ 2)⁻¹ = ω ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← this]; exact min_le_right _ _

lemma atomWeight_sin_le {d : ℝ} (hd : 1 / 2 ≤ d) {ω : ℝ} (hω : 0 < ω) (u : ℝ) :
    |atomWeight d ω * Real.sin (ω * u)| ≤ (|u| + 1) * min 1 (ω ^ 2)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := atomWeight_bounds hd hω
  rw [abs_mul, abs_of_nonneg h0]
  rcases le_or_gt ω 1 with hω1 | hω1
  · have hm : min 1 (ω ^ 2)⁻¹ = 1 := by
      apply min_eq_left
      rw [one_le_inv₀ (by positivity)]; nlinarith
    rw [hm, mul_one]
    have hs : |Real.sin (ω * u)| ≤ ω * |u| := by
      have := Real.abs_sin_le_abs (x := ω * u); rwa [abs_mul, abs_of_pos hω] at this
    calc atomWeight d ω * |Real.sin (ω * u)| ≤ atomWeight d ω * (ω * |u|) :=
          mul_le_mul_of_nonneg_left hs h0
      _ = (atomWeight d ω * ω) * |u| := by ring
      _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right h1 (abs_nonneg u)
      _ ≤ |u| + 1 := by linarith
  · have hm : min 1 (ω ^ 2)⁻¹ = (ω ^ 2)⁻¹ := by
      apply min_eq_right
      rw [inv_le_one₀ (by positivity)]; nlinarith
    rw [hm]
    have hw : atomWeight d ω ≤ (ω ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]; exact h2
    have hs := Real.abs_sin_le_one (ω * u)
    calc atomWeight d ω * |Real.sin (ω * u)| ≤ (ω ^ 2)⁻¹ * 1 :=
          mul_le_mul hw hs (abs_nonneg _) (by positivity)
      _ ≤ (|u| + 1) * (ω ^ 2)⁻¹ := by
          rw [mul_one]; nlinarith [abs_nonneg u, inv_pos.mpr (by positivity : (0 : ℝ) < ω ^ 2)]

lemma integrable_stripKernel_sub_mul_abs_add_one (t : ℝ) :
    Integrable (fun u : ℝ => stripKernel (t - u) * (|u| + 1)) := by
  have h1 := integrable_stripKernel_mul_abs_add_one.comp_sub_left t
  have h2 := (integrable_stripKernel.comp_sub_left t).const_mul |t|
  refine Integrable.mono' (h1.add h2) ?_ (Filter.Eventually.of_forall fun u => ?_)
  · have := continuous_stripKernel
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · have hK := (stripKernel_pos (t - u)).le
    rw [Real.norm_of_nonneg (mul_nonneg hK (by positivity))]
    have : |u| ≤ |t - u| + |t| := by
      calc |u| = |t - (t - u)| := by ring_nf
        _ ≤ |t| + |t - u| := abs_sub _ _
        _ = |t - u| + |t| := add_comm _ _
    simp only [Pi.add_apply]
    nlinarith

lemma integrable_atom_prod {d : ℝ} (hd : 1 / 2 ≤ d) (t : ℝ) :
    Integrable (Function.uncurry fun u ω => stripKernel (t - u) * (atomWeight d ω * Real.sin (ω * u)))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hKm : Measurable stripKernel := continuous_stripKernel.measurable
  have hWm := measurable_atomWeight d
  have hfm : Measurable (Function.uncurry fun u ω =>
      stripKernel (t - u) * (atomWeight d ω * Real.sin (ω * u))) := by
    fun_prop
  have hB := (integrable_stripKernel_sub_mul_abs_add_one t).mul_prod
    (integrableOn_min_one_inv_sq : Integrable (fun ω : ℝ => min 1 (ω ^ 2)⁻¹) (volume.restrict (Ioi 0)))
  refine hB.mono' hfm.aestronglyMeasurable ?_
  have hs : MeasurableSet {p : ℝ × ℝ | ‖Function.uncurry (fun u ω =>
      stripKernel (t - u) * (atomWeight d ω * Real.sin (ω * u))) p‖ ≤
      stripKernel (t - p.1) * (|p.1| + 1) * min 1 (p.2 ^ 2)⁻¹} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).mpr (Filter.Eventually.of_forall fun u => ?_)
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun ω (hω : 0 < ω) => ?_
  simp only [mem_setOf_eq, Function.uncurry, Real.norm_eq_abs, abs_mul,
    abs_of_pos (stripKernel_pos (t - u))]
  have := atomWeight_sin_le hd hω u
  rw [abs_mul] at this
  calc stripKernel (t - u) * (|atomWeight d ω| * |Real.sin (ω * u)|)
      ≤ stripKernel (t - u) * ((|u| + 1) * min 1 (ω ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left this (stripKernel_pos _).le
    _ = stripKernel (t - u) * (|u| + 1) * min 1 (ω ^ 2)⁻¹ := by ring

lemma integrable_stripKernel_mul_atomCharge {d : ℝ} (hd : 1 / 2 ≤ d) (t : ℝ) :
    Integrable (fun u : ℝ => stripKernel (t - u) * atomCharge d u) := by
  have h := (integrable_atom_prod hd t).integral_prod_left
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Function.uncurry, atomCharge]
  rw [integral_const_mul]

/-- **The archimedean atom law.** For an atom at distance `d ≥ 1/2` from the critical line (a pole of `Γ_ℝ`),
the strip average of its integrated pole-line charge is its phase: `∫ K(t - u) a_d(u) du = arctan(t/d)`. -/
theorem atom_phase_eq_strip {d : ℝ} (hd : 1 / 2 ≤ d) (t : ℝ) :
    ∫ u : ℝ, stripKernel (t - u) * atomCharge d u = Real.arctan (t / d) := by
  have hd0 : 0 < d := by linarith
  have hswap := integral_integral_swap (integrable_atom_prod hd t)
  have hL : ∀ u, ∫ ω in Ioi (0 : ℝ), stripKernel (t - u) * (atomWeight d ω * Real.sin (ω * u)) =
      stripKernel (t - u) * atomCharge d u := by
    intro u; simp only [atomCharge]; rw [integral_const_mul]
  have hR : ∀ ω ∈ Ioi (0 : ℝ), ∫ u, stripKernel (t - u) * (atomWeight d ω * Real.sin (ω * u)) =
      Real.exp (-(d * ω)) * Real.sin (ω * t) / ω := by
    intro ω (hω : 0 < ω)
    have htr := stripKernel_transfer_sin hω.ne' t
    have e : (fun u => stripKernel (t - u) * (atomWeight d ω * Real.sin (ω * u))) =
        fun u => atomWeight d ω * (stripKernel (t - u) * Real.sin (ω * u)) := by
      funext u; ring
    rw [e, integral_const_mul, htr, ← mul_assoc, atomWeight_mul_stripMult d hω]
    ring
  simp_rw [hL] at hswap
  rw [hswap, setIntegral_congr_fun measurableSet_Ioi hR, laplace_sin_div hd0]

lemma integrable_stripKernel_sub_mul_self (t : ℝ) :
    Integrable (fun u : ℝ => stripKernel (t - u) * u) := by
  refine Integrable.mono' (integrable_stripKernel_sub_mul_abs_add_one t) ?_
    (Filter.Eventually.of_forall fun u => ?_)
  · have := continuous_stripKernel
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stripKernel_pos _)]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg u]) (stripKernel_pos _).le

/-! ### The lens -/

/-- The integrated pole-line charge of the lens at Euler depth `n`: the archimedean atoms at distances
`2j + 1/2` (`j ≤ n`, the poles of `Γ_ℝ` at `s = -2j`) plus the linear terms of `thetaSeq`. -/
noncomputable def lensCharge (n : ℕ) (u : ℝ) : ℝ :=
  u / 2 * Real.log n - ∑ j ∈ Finset.range (n + 1), atomCharge (2 * j + 1 / 2) u - u / 2 * Real.log Real.pi

/-- **The lens half of the phase–charge identity (finite depth).** Euler's approximant of the Riemann–Siegel
theta is the strip average of its integrated pole-line charge: `thetaSeq n t = ∫ K(t - u) Λ_n(u) du`. -/
theorem thetaSeq_eq_strip (n : ℕ) (t : ℝ) :
    thetaSeq n t = ∫ u : ℝ, stripKernel (t - u) * lensCharge n u := by
  have hd : ∀ j ∈ Finset.range (n + 1), (1 : ℝ) / 2 ≤ 2 * j + 1 / 2 := fun j _ => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  set S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range (n + 1), stripKernel (t - u) * atomCharge (2 * j + 1 / 2) u
    with hSdef
  have e : (fun u => stripKernel (t - u) * lensCharge n u) = fun u =>
      Real.log n / 2 * (stripKernel (t - u) * u) - S u - Real.log Real.pi / 2 * (stripKernel (t - u) * u) := by
    funext u; simp only [lensCharge, hSdef]; rw [mul_sub, mul_sub, Finset.mul_sum]; ring
  have hI := integrable_stripKernel_sub_mul_self t
  have hS : Integrable S :=
    integrable_finset_sum _ fun j hj => integrable_stripKernel_mul_atomCharge (hd j hj) t
  have step1 : ∫ u, (Real.log n / 2 * (stripKernel (t - u) * u) - S u -
      Real.log Real.pi / 2 * (stripKernel (t - u) * u)) =
      (∫ u, (Real.log n / 2 * (stripKernel (t - u) * u) - S u)) -
        ∫ u, Real.log Real.pi / 2 * (stripKernel (t - u) * u) :=
    integral_sub ((hI.const_mul _).sub hS) (hI.const_mul _)
  have step2 : ∫ u, (Real.log n / 2 * (stripKernel (t - u) * u) - S u) =
      (∫ u, Real.log n / 2 * (stripKernel (t - u) * u)) - ∫ u, S u :=
    integral_sub (hI.const_mul _) hS
  have step3 : ∫ u, S u = ∑ j ∈ Finset.range (n + 1), Real.arctan (t / (2 * j + 1 / 2)) := by
    simp only [hSdef]
    rw [integral_finset_sum _ fun j hj => integrable_stripKernel_mul_atomCharge (hd j hj) t]
    exact Finset.sum_congr rfl fun j hj => atom_phase_eq_strip (hd j hj) t
  rw [e, step1, step2, step3, integral_const_mul, integral_const_mul, integral_stripKernel_sub_mul]
  unfold thetaSeq
  ring

/-- The Riemann–Siegel theta is the limit of the strip averages of the lens charges. -/
theorem tendsto_strip_lensCharge (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => ∫ u : ℝ, stripKernel (t - u) * lensCharge n u) Filter.atTop
      (nhds (rsTheta t)) := by
  simpa only [thetaSeq_eq_strip] using tendsto_thetaSeq t

lemma integrable_stripKernel_mul_lensCharge (n : ℕ) (t : ℝ) :
    Integrable (fun u : ℝ => stripKernel (t - u) * lensCharge n u) := by
  have hd : ∀ j ∈ Finset.range (n + 1), (1 : ℝ) / 2 ≤ 2 * j + 1 / 2 := fun j _ => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hI := integrable_stripKernel_sub_mul_self t
  have hS : Integrable (fun u => ∑ j ∈ Finset.range (n + 1),
      stripKernel (t - u) * atomCharge (2 * j + 1 / 2) u) :=
    integrable_finset_sum _ fun j hj => integrable_stripKernel_mul_atomCharge (hd j hj) t
  refine (((hI.const_mul (Real.log n / 2)).sub hS).sub (hI.const_mul (Real.log Real.pi / 2))).congr
    (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply, lensCharge]
  rw [mul_sub, mul_sub, Finset.mul_sum]
  ring

/-- **The phase–charge identity at finite depth.** Lens approximant minus prime phase is the strip average of
the lens charge minus the primes' Clausen charges. -/
theorem thetaSeq_sub_primePhase_eq_strip (n X : ℕ) (t : ℝ) :
    thetaSeq n t - primePhase X t = ∫ u : ℝ, stripKernel (t - u) *
      (lensCharge n u - ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, clausenCharge (Real.log p) u) := by
  have hl : ∀ p ∈ (Finset.range (X + 1)).filter Nat.Prime, 0 < Real.log p :=
    fun p hp => Real.log_pos (prime_one_lt (Finset.mem_filter.mp hp).2)
  have hC : Integrable (fun u : ℝ => stripKernel (t - u) *
      ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, clausenCharge (Real.log p) u) := by
    simp_rw [Finset.mul_sum]
    exact integrable_finset_sum _ fun p hp => integrable_stripKernel_mul_clausen (hl p hp) t
  simp_rw [mul_sub]
  rw [integral_sub (integrable_stripKernel_mul_lensCharge n t) hC, ← thetaSeq_eq_strip,
    ← primePhase_eq_strip_clausen]

/-- **ζ's sieve phase from the pole-line charges.** As the lens depth `n → ∞`, the strip averages of
`Λ_n - Σ_{p ≤ X} A_{log p}` tend to the sieve phase `Φ_X(t) = θ(t) - primePhase X t`. -/
theorem tendsto_strip_phaseCharge (X : ℕ) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => ∫ u : ℝ, stripKernel (t - u) *
      (lensCharge n u - ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, clausenCharge (Real.log p) u))
      Filter.atTop (nhds (zetaSievePhase X t)) := by
  simp_rw [← thetaSeq_sub_primePhase_eq_strip]
  exact (tendsto_thetaSeq t).sub_const _

end Generations
