import RH_ZeroSq

/-!
# Two tools for the Euler product at `½ + it`: the zeros seen from the height `t`, and one oscillating integral

Under GRH a zero is `ρ = ½ + iγ`. At the point `s = ½ + it`, `u^ρ · u^{−s−1} = u^{i(γ − t) − 1}`, so each zero enters the
Euler product's integral through `∫ u^{iα − 1} (s/log u + 1/log² u) du` with `α = γ − t`. That integral is at most
`(4|s| + 4)/(|α| log A)` from `A` on (`dirichlet_integral_bound`). With `L(s, χ) ≠ 0` no zero has `γ = t`, and
`Σ 1/(|ρ| |γ − t|)` is bounded at every height (`zsumR_recip_dist_le`, from `RH.ZeroSq.zsumR_recip_sq_le` and the window count).
-/

set_option autoImplicit false

namespace RH.ZeroDist

open GlobalTheory.Mem.An

/-- The point `s = ½ + it` of the critical line. -/
noncomputable def sPt (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * Complex.I

/-- A zero of the strip at distance at least `1` from the height `t` has
`1/(‖ρ‖ |Im ρ − t|) ≤ (3 + |t|) · 1/(‖ρ‖ ‖ρ + 1‖)`. On the deep RH route: the zeros of `zsumR_recip_dist_le` far from `t`
are controlled by `RH.ZeroSq.zsumR_recip_sq_le`. -/
theorem recip_dist_le_far (t : ℝ) (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hd : 1 ≤ |ρ.im - t|) :
    1 / (‖ρ‖ * |ρ.im - t|) ≤ (3 + |t|) * (1 / (‖ρ‖ * ‖ρ + 1‖)) := by
  have hn : 0 < ‖ρ‖ := lt_of_lt_of_le h0 ((le_abs_self _).trans (Complex.abs_re_le_norm ρ))
  have hn1 : 0 < ‖ρ + 1‖ := by
    have h := Complex.abs_re_le_norm (ρ + 1)
    rw [Complex.add_re, Complex.one_re] at h
    linarith [le_abs_self (ρ.re + 1)]
  have hb : ‖ρ + 1‖ ≤ (3 + |t|) * |ρ.im - t| := by
    have h := Complex.norm_le_abs_re_add_abs_im (ρ + 1)
    rw [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
      abs_of_pos (by linarith : 0 < ρ.re + 1)] at h
    have h2 : |ρ.im| ≤ |ρ.im - t| + |t| := by
      have := abs_add_le (ρ.im - t) t
      rwa [sub_add_cancel] at this
    nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hd)]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb hn.le]

open Classical in
/-- The zeros of a finite set `S` lying in the window `|Im ρ − t| ≤ T`, weighted with multiplicity by a nonnegative `f`, sum
to at most that window's `zsumR χ t T f`. On the deep RH route: the zeros of `zsumR_recip_dist_le` near `t` are bounded by
one window, whatever the height `T`. -/
theorem sum_ite_le_zsumR {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) (S : Finset ℂ) (f : ℂ → ℝ)
    (hf : ∀ ρ, 0 ≤ f ρ) :
    ∑ ρ ∈ S, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t T then f ρ else 0) ≤ zsumR χ t T f := by
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact (GlobalTheory.ExplicitFormulaRight.zfin χ t T).mem_toFinset.mpr hx.2
  · intro x _ _
    exact mul_nonneg (Nat.cast_nonneg _) (hf x)

/-- **The zeros seen from the height `t`**: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`, the sum
`Σ_{|γ| ≤ T} 1/(|ρ| |γ − t|)` is bounded uniformly in `T`. On the deep RH route: what makes the Euler product's zero sum
converge. -/
theorem zsumR_recip_dist_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ T : ℝ, 0 ≤ T → zsumR χ 0 T (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) ≤ Z := by
  classical
  obtain ⟨C, hC, hCb⟩ := RH.ZeroSq.zsumR_recip_sq_le
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hw0 : ∀ ρ : ℂ, 0 ≤ 1 / (‖ρ‖ * |ρ.im - t|) := fun ρ => by positivity
  have hR : 0 ≤ zsumR χ t 1 (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)) := by
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]
    exact Finset.sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (hw0 ρ)
  have hK : 0 ≤ 3 + |t| := by positivity
  refine ⟨(3 + |t|) * (C * (Real.log (3 * q) + 1)) + zsumR χ t 1 (fun ρ => 1 / (‖ρ‖ * |ρ.im - t|)), ?_,
    fun T hT => ?_⟩
  · have : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
    exact add_nonneg (mul_nonneg hK (mul_nonneg hC.le (by linarith))) hR
  · have hsq := hCb q χ hχ hG T hT
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq χ 0 T] at hsq
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq χ 0 T]
    set F := (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).toFinset with hF
    have hpt : ∀ ρ ∈ F, (zmult χ ρ : ℝ) * (1 / (‖ρ‖ * |ρ.im - t|)) ≤
        (3 + |t|) * ((zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖))) +
          (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0) := by
      intro ρ hρ
      obtain ⟨h0, h1, -, hL⟩ := (GlobalTheory.ExplicitFormulaRight.zfin χ 0 T).mem_toFinset.mp hρ
      have hm : (0 : ℝ) ≤ zmult χ ρ := Nat.cast_nonneg _
      by_cases hd : |ρ.im - t| ≤ 1
      · rw [if_pos ⟨h0, h1, hd, hL⟩]
        have : 0 ≤ (3 + |t|) * ((zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖))) := by positivity
        linarith
      · have hfar := recip_dist_le_far t ρ h0 h1 (not_le.mp hd).le
        have hite : 0 ≤ (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0) := by
          apply mul_nonneg hm
          split_ifs
          · exact hw0 ρ
          · exact le_rfl
        have := mul_le_mul_of_nonneg_left hfar hm
        nlinarith
    calc ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (1 / (‖ρ‖ * |ρ.im - t|))
        ≤ ∑ ρ ∈ F, ((3 + |t|) * ((zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖))) +
          (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (3 + |t|) * ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (1 / (‖ρ‖ * ‖ρ + 1‖)) +
          ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ t 1 then 1 / (‖ρ‖ * |ρ.im - t|) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsq hK) (sum_ite_le_zsumR χ t 1 F _ hw0)

/-- **Integration by parts against a nonnegative nonincreasing weight**: if `F' = dF/du` is continuous on `[A, B]`,
`‖F‖ ≤ M` there, and the real `φ ≥ 0` has continuous derivative `φ' ≤ 0` there, then `‖∫_A^B F' φ‖ ≤ 2 M φ(A)`. On the deep
RH route: it bounds each piece of the oscillating integral in `dirichlet_integral_bound`. -/
theorem norm_integral_mul_antitone_le {A B M : ℝ} (hAB : A ≤ B) {F F' : ℝ → ℂ} {φ φ' : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Icc A B, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Set.Icc A B))
    (hFM : ∀ x ∈ Set.Icc A B, ‖F x‖ ≤ M)
    (hφ : ∀ x ∈ Set.Icc A B, HasDerivAt φ (φ' x) x) (hφ' : ContinuousOn φ' (Set.Icc A B))
    (hφ0 : ∀ x ∈ Set.Icc A B, 0 ≤ φ x) (hφ'0 : ∀ x ∈ Set.Icc A B, φ' x ≤ 0) :
    ‖∫ x in A..B, F' x * (φ x : ℂ)‖ ≤ 2 * M * φ A := by
  have hu : Set.uIcc A B = Set.Icc A B := Set.uIcc_of_le hAB
  have hAm : A ∈ Set.Icc A B := ⟨le_rfl, hAB⟩
  have hBm : B ∈ Set.Icc A B := ⟨hAB, le_rfl⟩
  have hφc : ∀ x ∈ Set.uIcc A B, HasDerivAt (fun y => (φ y : ℂ)) ((φ' x : ℝ) : ℂ) x := by
    intro x hx; rw [hu] at hx; exact (hφ x hx).ofReal_comp
  have hF2 : ∀ x ∈ Set.uIcc A B, HasDerivAt F (F' x) x := by
    intro x hx; rw [hu] at hx; exact hF x hx
  have hint1 : IntervalIntegrable (fun x => ((φ' x : ℝ) : ℂ)) MeasureTheory.volume A B := by
    apply ContinuousOn.intervalIntegrable; rw [hu]; exact Complex.continuous_ofReal.comp_continuousOn hφ'
  have hint2 : IntervalIntegrable F' MeasureTheory.volume A B := by
    apply ContinuousOn.intervalIntegrable; rw [hu]; exact hF'
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφc hF2 hint1 hint2
  have hFTC : ∫ x in A..B, φ' x = φ B - φ A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx; rw [hu] at hx; exact hφ x hx
    · apply ContinuousOn.intervalIntegrable; rw [hu]; exact hφ'
  have hI : ‖∫ x in A..B, ((φ' x : ℝ) : ℂ) * F x‖ ≤ M * (φ A - φ B) := by
    calc ‖∫ x in A..B, ((φ' x : ℝ) : ℂ) * F x‖ ≤ ∫ x in A..B, -(φ' x) * M := by
          apply intervalIntegral.norm_integral_le_of_norm_le hAB
          · refine Filter.Eventually.of_forall (fun x hx => ?_)
            have hx' : x ∈ Set.Icc A B := Set.Ioc_subset_Icc_self hx
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (hφ'0 x hx')]
            exact mul_le_mul_of_nonneg_left (hFM x hx') (by linarith [hφ'0 x hx'])
          · apply ContinuousOn.intervalIntegrable; rw [hu]; exact (hφ'.neg).mul continuousOn_const
      _ = M * (φ A - φ B) := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, hFTC]; ring
  have hcomm : (fun x => F' x * (φ x : ℂ)) = fun x => (φ x : ℂ) * F' x := funext fun x => mul_comm _ _
  rw [hcomm, e]
  have h1 : ‖(φ B : ℂ) * F B‖ ≤ φ B * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ0 B hBm)]
    exact mul_le_mul_of_nonneg_left (hFM B hBm) (hφ0 B hBm)
  have h2 : ‖(φ A : ℂ) * F A‖ ≤ φ A * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ0 A hAm)]
    exact mul_le_mul_of_nonneg_left (hFM A hAm) (hφ0 A hAm)
  calc ‖(φ B : ℂ) * F B - (φ A : ℂ) * F A - ∫ x in A..B, ((φ' x : ℝ) : ℂ) * F x‖
      ≤ ‖(φ B : ℂ) * F B‖ + ‖(φ A : ℂ) * F A‖ + ‖∫ x in A..B, ((φ' x : ℝ) : ℂ) * F x‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ φ B * M + φ A * M + M * (φ A - φ B) := by gcongr
    _ = 2 * M * φ A := by ring

/-- For `a > 0`, `L > ½` and `n ≥ 0`, `n · 2a⁻¹L⁻¹ + 2a⁻¹L⁻² ≤ (4n + 4)/(aL)`. On the deep RH route: the arithmetic closing
`dirichlet_integral_bound`. -/
theorem two_pieces_le (a L n : ℝ) (ha : 0 < a) (hL : 1 / 2 < L) (hn : 0 ≤ n) :
    n * (2 * (1 / a) * L⁻¹) + 2 * (1 / a) * (L ^ 2)⁻¹ ≤ (4 * n + 4) / (a * L) := by
  have hL0 : 0 < L := by linarith
  have e : n * (2 * (1 / a) * L⁻¹) + 2 * (1 / a) * (L ^ 2)⁻¹ = (2 * n + 2 * L⁻¹) / (a * L) := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : L⁻¹ < 2 := by rw [inv_lt_comm₀ hL0 (by norm_num)]; linarith
  linarith

/-- **One oscillating integral**: for real `α ≠ 0` and `3 ≤ A ≤ B`,
`|∫_A^B u^{iα − 1} (s/log u + 1/log² u) du| ≤ (4|s| + 4)/(|α| log A)`. -/
theorem dirichlet_integral_bound (α : ℝ) (hα : α ≠ 0) (s : ℂ) {A B : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ‖∫ u in A..B, (u : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (s / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2)‖ ≤
      (4 * ‖s‖ + 4) / (|α| * Real.log A) := by
  set r : ℂ := (α : ℂ) * Complex.I with hr
  have hr0 : r ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) Complex.I_ne_zero
  have hpos : ∀ x ∈ Set.Icc A B, 0 < x := fun x hx => by linarith [hx.1]
  have hlpos : ∀ x ∈ Set.Icc A B, 0 < Real.log x := fun x hx => Real.log_pos (by linarith [hx.1])
  have hF : ∀ x ∈ Set.Icc A B, HasDerivAt (fun y : ℝ => (y : ℂ) ^ r / r)
      ((x : ℂ) ^ ((α : ℂ) * Complex.I - 1)) x := by
    intro x hx
    exact ((hasDerivAt_ofReal_cpow_const (hpos x hx).ne' hr0).div_const r).congr_deriv
      (mul_div_cancel_left₀ _ hr0)
  have hF' : ContinuousOn (fun x : ℝ => (x : ℂ) ^ ((α : ℂ) * Complex.I - 1)) (Set.Icc A B) := by
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (hpos x hx).ne')).continuousWithinAt
  have hFM : ∀ x ∈ Set.Icc A B, ‖(fun y : ℝ => (y : ℂ) ^ r / r) x‖ ≤ 1 / |α| := by
    intro x hx
    simp only
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (hpos x hx)]
    simp [hr, Complex.norm_real]
  have hφ1 : ∀ x ∈ Set.Icc A B, HasDerivAt (fun y => (Real.log y)⁻¹) (-(x⁻¹) / Real.log x ^ 2) x :=
    fun x hx => (Real.hasDerivAt_log (hpos x hx).ne').inv (hlpos x hx).ne'
  have hφ2 : ∀ x ∈ Set.Icc A B, HasDerivAt (fun y => (Real.log y ^ 2)⁻¹)
      (-(2 * Real.log x * x⁻¹) / (Real.log x ^ 2) ^ 2) x := fun x hx =>
    (((Real.hasDerivAt_log (hpos x hx).ne').pow 2).inv (pow_ne_zero 2 (hlpos x hx).ne')).congr_deriv (by norm_num)
  have hlog : ContinuousOn Real.log (Set.Icc A B) := Real.continuousOn_log.mono fun x hx => (hpos x hx).ne'
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc A B) := continuousOn_inv₀.mono fun x hx => (hpos x hx).ne'
  have hφ1' : ContinuousOn (fun x : ℝ => -(x⁻¹) / Real.log x ^ 2) (Set.Icc A B) :=
    hinv.neg.div (hlog.pow 2) fun x hx => pow_ne_zero 2 (hlpos x hx).ne'
  have hφ2' : ContinuousOn (fun x : ℝ => -(2 * Real.log x * x⁻¹) / (Real.log x ^ 2) ^ 2) (Set.Icc A B) :=
    ((continuousOn_const.mul hlog).mul hinv).neg.div ((hlog.pow 2).pow 2)
      fun x hx => pow_ne_zero 2 (pow_ne_zero 2 (hlpos x hx).ne')
  have b1 := norm_integral_mul_antitone_le hAB hF hF' hFM hφ1 hφ1'
    (fun x hx => (inv_pos.mpr (hlpos x hx)).le)
    (fun x hx => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (hpos x hx).le)) (sq_nonneg _))
  have b2 := norm_integral_mul_antitone_le hAB hF hF' hFM hφ2 hφ2'
    (fun x hx => (inv_pos.mpr (pow_pos (hlpos x hx) 2)).le)
    (fun x hx => div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg zero_le_two (hlpos x hx).le) (inv_nonneg.mpr (hpos x hx).le)))
      (sq_nonneg _))
  have hc1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (((Real.log x)⁻¹ : ℝ) : ℂ))
      (Set.Icc A B) :=
    hF'.mul (Complex.continuous_ofReal.comp_continuousOn (hlog.inv₀ fun x hx => (hlpos x hx).ne'))
  have hc2 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (((Real.log x ^ 2)⁻¹ : ℝ) : ℂ))
      (Set.Icc A B) := hF'.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hlog.pow 2).inv₀ fun x hx => pow_ne_zero 2 (hlpos x hx).ne'))
  have hu : Set.uIcc A B = Set.Icc A B := Set.uIcc_of_le hAB
  have hi1 : IntervalIntegrable
      (fun x : ℝ => s * ((x : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (((Real.log x)⁻¹ : ℝ) : ℂ)))
      MeasureTheory.volume A B := by
    apply ContinuousOn.intervalIntegrable; rw [hu]; exact continuousOn_const.mul hc1
  have hi2 : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (((Real.log x ^ 2)⁻¹ : ℝ) : ℂ))
      MeasureTheory.volume A B := by
    apply ContinuousOn.intervalIntegrable; rw [hu]; exact hc2
  have hsplit : (fun u : ℝ => (u : ℂ) ^ ((α : ℂ) * Complex.I - 1) *
      (s / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2)) =
      fun u : ℝ => s * ((u : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (((Real.log u)⁻¹ : ℝ) : ℂ)) +
        (u : ℂ) ^ ((α : ℂ) * Complex.I - 1) * (((Real.log u ^ 2)⁻¹ : ℝ) : ℂ) := by
    funext u
    push_cast
    ring
  rw [hsplit, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hL : (1 : ℝ) / 2 < Real.log A := by
    have := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ A)
    linarith [Real.log_two_gt_d9]
  calc _ ≤ ‖s‖ * (2 * (1 / |α|) * (Real.log A)⁻¹) + 2 * (1 / |α|) * (Real.log A ^ 2)⁻¹ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
    _ ≤ (4 * ‖s‖ + 4) / (|α| * Real.log A) := two_pieces_le _ _ _ (abs_pos.mpr hα) hL (norm_nonneg s)

end RH.ZeroDist
