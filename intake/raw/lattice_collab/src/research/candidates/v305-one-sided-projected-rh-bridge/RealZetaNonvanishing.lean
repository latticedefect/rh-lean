import OriginalMellinRH

/-!
# Real-axis nonvanishing of `Generations.zetaReg` on `(0, ∞)`

V305 Supplier B (`RealZetaNonvanishing.lean`). Proves unconditionally that
`Generations.zetaReg (r : ℂ) ≠ 0` for every real `r > 0`, without assuming RH or any
nonreal zero-free region:
* For `1 ≤ r`, reuses `Generations.zetaReg_ne_zero_of_one_le_re`.
* For `0 < r < 1`, defines the paired alternating Dirichlet series
  `etaPaired s = ∑' n : ℕ, ((2 * n + 1 : ℂ) ^ (-s) - (2 * n + 2 : ℂ) ^ (-s))`,
  proves holomorphy on `{s : ℂ | 0 < s.re}`, extends
  `(s - 1) * etaPaired s = (1 - (2 : ℂ) ^ (1 - s)) * Generations.zetaReg s`
  across `{s : ℂ | 0 < s.re}` from `{s : ℂ | 1 < s.re}`, and uses strict positivity of
  the paired real terms at `r > 0`.
-/

noncomputable section
open Complex Filter Topology Set

namespace DesertTargetAudit.V305

private def etaTerm (n : ℕ) (s : ℂ) : ℂ :=
  (2 * (n : ℂ) + 1) ^ (-s) - (2 * (n : ℂ) + 2) ^ (-s)

private def etaPaired (s : ℂ) : ℂ :=
  ∑' n : ℕ, etaTerm n s

private lemma differentiable_etaTerm (n : ℕ) : Differentiable ℂ (etaTerm n) := by
  have h1 : (2 * (n : ℂ) + 1) ≠ 0 := by
    rw [show (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by
      simp only [ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_one]]
    exact ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1).ne'
  have h2 : (2 * (n : ℂ) + 2) ≠ 0 := by
    rw [show (2 * (n : ℂ) + 2) = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) by
      simp only [ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast]]
    exact ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2).ne'
  intro s
  unfold etaTerm
  exact (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))

private lemma norm_etaTerm_le (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖etaTerm n w‖ ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
  let a : ℝ := 2 * (n : ℝ) + 1
  let b : ℝ := 2 * (n : ℝ) + 2
  have ha_def : a = 2 * (n : ℝ) + 1 := rfl
  have hb_def : b = 2 * (n : ℝ) + 2 := rfl
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha_pos : 0 < a := by linarith
  have hab : a ≤ b := by linarith
  have hw_ne : -w ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [neg_re, zero_re] at hre
    linarith
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ (-w)
  let g' : ℝ → ℂ := fun x => (-w) * (x : ℂ) ^ (-w - 1)
  have hg_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    exact (hasDerivAt_ofReal_cpow_const hx_pos.ne' hw_ne).hasDerivWithinAt
  have hg_bound : ∀ x ∈ Ico a b, ‖g' x‖ ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hn1_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
    have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by linarith
    have hn1_le_x : ((n + 1 : ℕ) : ℝ) ≤ x := by linarith [hx.1]
    have hnorm : ‖g' x‖ = ‖w‖ * x ^ (-w.re - 1) := by
      dsimp [g']
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, neg_re, one_re]
    have hrpow : x ^ (-w.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hn1_pos hn1_le_x (by linarith : -w.re - 1 ≤ 0)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hrpow (norm_nonneg w)
  have hseg :=
    norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv hg_bound b (right_mem_Icc.mpr hab)
  have hba : b - a = 1 := by linarith
  have hga : g a = (2 * (n : ℂ) + 1) ^ (-w) := by
    dsimp [g, a]
    simp only [ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_one]
  have hgb : g b = (2 * (n : ℂ) + 2) ^ (-w) := by
    dsimp [g, b]
    simp only [ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast]
  have heta : ‖etaTerm n w‖ = ‖g b - g a‖ := by
    rw [etaTerm, ← hga, ← hgb, norm_sub_rev]
  rw [hba, mul_one, ← heta] at hseg
  exact hseg

private lemma differentiableOn_etaPaired :
    DifferentiableOn ℂ etaPaired {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  let δ : ℝ := s₀.re / 2
  have hδ_eq : δ = s₀.re / 2 := rfl
  have hδ : 0 < δ := half_pos hs₀'
  let B : Set ℂ := Metric.ball s₀ δ
  have hBo : IsOpen B := Metric.isOpen_ball
  have hs₀B : s₀ ∈ B := Metric.mem_ball_self hδ
  let u : ℕ → ℝ := fun n => (δ + ‖s₀‖) * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1)
  have hu : Summable u :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -δ - 1 < -1))).mul_left (δ + ‖s₀‖)
  have hBdiff : DifferentiableOn ℂ etaPaired B := by
    unfold etaPaired
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n => (differentiable_etaTerm n).differentiableOn) hBo ?_
    intro n w hw
    have hdist : ‖w - s₀‖ < δ := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hw
    have habs : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm (w - s₀)
    have hw_re_ge : δ ≤ w.re := by
      have h1 : -‖w - s₀‖ ≤ (w - s₀).re := (abs_le.mp habs).1
      have h2 : (w - s₀).re = w.re - s₀.re := sub_re w s₀
      linarith
    have hw_pos : 0 < w.re := lt_of_lt_of_le hδ hw_re_ge
    have hw_norm : ‖w‖ ≤ δ + ‖s₀‖ := by
      calc ‖w‖ = ‖(w - s₀) + s₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le (w - s₀) s₀
        _ ≤ δ + ‖s₀‖ := by linarith
    have hn1_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hn1_ge (by linarith : -w.re - 1 ≤ -δ - 1)
    have hpos_rpow : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by positivity
    have hpos_coef : 0 ≤ δ + ‖s₀‖ := by positivity
    calc ‖etaTerm n w‖
        ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := norm_etaTerm_le n hw_pos
      _ ≤ (δ + ‖s₀‖) * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
          mul_le_mul_of_nonneg_right hw_norm hpos_rpow
      _ ≤ (δ + ‖s₀‖) * ((n + 1 : ℕ) : ℝ) ^ (-δ - 1) :=
          mul_le_mul_of_nonneg_left hrpow hpos_coef
  exact (hBdiff.differentiableAt (hBo.mem_nhds hs₀B)).differentiableWithinAt

private lemma etaPaired_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaPaired s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  let f : ℕ → ℂ := fun k => 1 / ((k : ℂ) + 1) ^ s
  have hzeta : riemannZeta s = ∑' k : ℕ, f k := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hf_sum : Summable f := by
    refine ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)).congr ?_
    intro n
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one]
  have hinj_even : Function.Injective (fun n : ℕ => 2 * n) :=
    mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)
  have hinj_odd : Function.Injective (fun n : ℕ => 2 * n + 1) :=
    (add_left_injective 1).comp hinj_even
  have he_sum : Summable (fun n : ℕ => f (2 * n)) := hf_sum.comp_injective hinj_even
  have ho_sum : Summable (fun n : ℕ => f (2 * n + 1)) := hf_sum.comp_injective hinj_odd
  have hsplit : (∑' n : ℕ, f (2 * n)) + ∑' n : ℕ, f (2 * n + 1) = ∑' k : ℕ, f k :=
    tsum_even_add_odd he_sum ho_sum
  have he_eq (n : ℕ) : f (2 * n) = (2 * (n : ℂ) + 1) ^ (-s) := by
    dsimp [f]
    rw [one_div, ← Complex.cpow_neg]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  have ho_eq1 (n : ℕ) : f (2 * n + 1) = (2 * (n : ℂ) + 2) ^ (-s) := by
    dsimp [f]
    have hbase : (((2 * n + 1 : ℕ) : ℂ) + 1) = 2 * (n : ℂ) + 2 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [hbase, one_div, ← Complex.cpow_neg]
  have ho_eq2 (n : ℕ) : f (2 * n + 1) = (2 : ℂ) ^ (-s) * f n := by
    dsimp [f]
    have h1 : (((2 * n + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        ofReal_ofNat, ofReal_add, ofReal_natCast, ofReal_one]
      ring
    have hmul : (((2 * n + 1 : ℕ) : ℂ) + 1) ^ s = (2 : ℂ) ^ s * ((n : ℂ) + 1) ^ s := by
      rw [h1,
        Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 2)
          (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) s,
        ofReal_ofNat, ofReal_add, ofReal_natCast, ofReal_one]
    rw [hmul, ← one_div_mul_one_div, one_div ((2 : ℂ) ^ s), ← Complex.cpow_neg]
  have hterm (n : ℕ) : etaTerm n s = f (2 * n) - f (2 * n + 1) := by
    rw [etaTerm, he_eq n, ho_eq1 n]
  have heta : etaPaired s = (∑' n : ℕ, f (2 * n)) - ∑' n : ℕ, f (2 * n + 1) := by
    unfold etaPaired
    rw [tsum_congr hterm]
    exact he_sum.tsum_sub ho_sum
  have hodd_tsum : (∑' n : ℕ, f (2 * n + 1)) = (2 : ℂ) ^ (-s) * ∑' k : ℕ, f k := by
    rw [tsum_congr ho_eq2]
    exact hf_sum.tsum_mul_left ((2 : ℂ) ^ (-s))
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add (x := 2) 1 (-s) (by norm_num : (2 : ℂ) ≠ 0),
      Complex.cpow_one]
  have heven_tsum : (∑' n : ℕ, f (2 * n)) = (∑' k : ℕ, f k) - ∑' n : ℕ, f (2 * n + 1) :=
    eq_sub_of_add_eq hsplit
  rw [heta, heven_tsum, hodd_tsum, ← hzeta, h2pow]
  ring

private lemma sub_one_mul_etaPaired_eq {s : ℂ} (hs : 0 < s.re) :
    (s - 1) * etaPaired s = (1 - (2 : ℂ) ^ (1 - s)) * Generations.zetaReg s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  have hsU : s ∈ U := hs
  have hsub : DifferentiableOn ℂ (fun z : ℂ => z - 1) U :=
    (differentiable_id.sub_const 1).differentiableOn
  have ha1 : AnalyticOnNhd ℂ (fun z : ℂ => (z - 1) * etaPaired z) U :=
    (hsub.mul differentiableOn_etaPaired).analyticOnNhd hUo
  have h2pow_diff : Differentiable ℂ (fun z : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - z)) := by
    intro z
    exact (differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_id.const_sub 1).const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0)))
  have ha2 : AnalyticOnNhd ℂ
      (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * Generations.zetaReg z) U :=
    (h2pow_diff.mul Generations.differentiable_zetaReg).differentiableOn.analyticOnNhd hUo
  refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc h2U ?_ hsU
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  have hz' : 1 < z.re := hz
  have hz1 : z ≠ 1 := by
    rintro rfl
    norm_num at hz'
  rw [etaPaired_eq_of_one_lt_re hz', Generations.zetaReg_of_ne hz1]
  ring

private lemma etaPaired_ofReal_ne_zero {r : ℝ} (hr : 0 < r) :
    etaPaired (r : ℂ) ≠ 0 := by
  let g : ℕ → ℝ := fun n => (2 * (n : ℝ) + 1) ^ (-r) - (2 * (n : ℝ) + 2) ^ (-r)
  have hcast (n : ℕ) : ((g n : ℝ) : ℂ) = etaTerm n (r : ℂ) := by
    dsimp [g, etaTerm]
    rw [ofReal_sub,
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1) (-r),
      Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2) (-r)]
    simp only [ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_one, ofReal_neg]
  have hg_pos (n : ℕ) : 0 < g n :=
    sub_pos.mpr
      (Real.rpow_lt_rpow_of_neg
        (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)
        (by linarith : 2 * (n : ℝ) + 1 < 2 * (n : ℝ) + 2)
        (by linarith : -r < 0))
  have hr_re : 0 < (r : ℂ).re := by
    rw [ofReal_re]
    exact hr
  have hg_norm (n : ℕ) : ‖g n‖ ≤ ‖(r : ℂ)‖ * ((n + 1 : ℕ) : ℝ) ^ (-r - 1) := by
    rw [← Complex.norm_real, hcast n]
    have hb := norm_etaTerm_le n hr_re
    rw [ofReal_re] at hb
    exact hb
  have hmaj : Summable (fun n : ℕ => ‖(r : ℂ)‖ * ((n + 1 : ℕ) : ℝ) ^ (-r - 1)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -r - 1 < -1))).mul_left ‖(r : ℂ)‖
  have hg_sum : Summable g := Summable.of_norm_bounded hmaj hg_norm
  have hg_tsum_pos : 0 < ∑' n : ℕ, g n :=
    lt_of_lt_of_le (hg_pos 0) (hg_sum.le_tsum 0 (fun j _ => (hg_pos j).le))
  have heq : etaPaired (r : ℂ) = ((∑' n : ℕ, g n : ℝ) : ℂ) := by
    unfold etaPaired
    rw [ofReal_tsum]
    exact tsum_congr (fun n => (hcast n).symm)
  rw [heq]
  exact ofReal_ne_zero.mpr hg_tsum_pos.ne'

/-- Unconditional nonvanishing of `Generations.zetaReg` along the positive real ray `(0, ∞)`. -/
theorem zetaReg_ne_zero_of_pos_real {r : ℝ} (hr : 0 < r) :
    Generations.zetaReg (r : ℂ) ≠ 0 := by
  rcases le_or_gt 1 r with hr1 | hr1
  · have hre : 1 ≤ (r : ℂ).re := by
      rw [ofReal_re]
      exact hr1
    exact Generations.zetaReg_ne_zero_of_one_le_re hre
  · have hr_re : 0 < (r : ℂ).re := by
      rw [ofReal_re]
      exact hr
    have hsub_ne : (r : ℂ) - 1 ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [sub_re, ofReal_re, one_re, zero_re] at hre
      linarith
    have hlhs_ne : ((r : ℂ) - 1) * etaPaired (r : ℂ) ≠ 0 :=
      mul_ne_zero hsub_ne (etaPaired_ofReal_ne_zero hr)
    have hid := sub_one_mul_etaPaired_eq hr_re
    intro hzero
    rw [hzero, mul_zero] at hid
    exact hlhs_ne hid

end DesertTargetAudit.V305

end
