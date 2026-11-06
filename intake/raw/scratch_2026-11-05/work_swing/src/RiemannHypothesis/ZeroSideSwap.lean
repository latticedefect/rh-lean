import RiemannHypothesis.MellinAtom
import RiemannHypothesis.Hadamard

/-!
# `ZeroSideSwap` — W3 stage 3b (the zero-side swap)

On a vertical line `Re = σ` with `σ > 1` (so the line lies to the right of every
zero of `ξ`, since each zero has `Re ρ < 1`), the `τ`-integral of the window
transform `mellinWindow g (σ+iτ)` against Hadamard's zero series of `ξ′/ξ`
(S4′, `logDeriv_xi_eq_add_tsum`) is swapped with the sum over zeros:

`∫τ M_g(σ+iτ)·Σ_ρ m_ρ(1/(s−ρ)+1/ρ) = Σ_ρ m_ρ·∫τ M_g(σ+iτ)·(1/(s−ρ)+1/ρ)`.

The swap runs through `MeasureTheory.integral_tsum_of_summable_integral_norm`,
all three of whose inputs are now assembled here:

* `zeroTerm_integrable` — each `τ`-term is integrable, from the window's
  `C/(1+τ²)` decay (`mellinWindow_decay`) against the bounded factor
  `1/(s−ρ)+1/ρ` (bounded since the line avoids `ρ`, so `‖s−ρ‖ ≥ |σ−ρ.re| > 0`);
* `zeroTerm_summable_integral_norm` — absolute `L¹`-in-`τ` summability of the
  zero masses. PROVED: the cancellation `1/(s−ρ)+1/ρ = s/((s−ρ)ρ)` reduces each
  per-zero integral to `m_ρ·∫τ ‖M_g‖·‖s‖/(‖s−ρ‖‖ρ‖) ≤ K·m_ρ·log(2+‖ρ‖)/‖ρ‖²`
  (`zeroTerm_integral_norm_le`), and the majorant is summed by the dyadic-mass
  bucket argument with the extra `log` factor (`xiZeros_summable_divisor_log_inv_sq`),
  discarding the finitely many zeros with `‖ρ‖ < 2`;
* the `tsum_mul_left` / `integral_const_mul` bookkeeping that re-assembles the
  two sides.

The honest decomposition leaves ONE named residue: `window_pole_integral_bound`,
the purely real-analytic two-parameter estimate
`∫τ ‖M_g(σ+iτ)‖·‖s‖/(‖s−ρ‖‖ρ‖) ≤ K·log(2+‖ρ‖)/‖ρ‖²`. Its `log`-type near/far
proof needs antiderivatives (`∫ x/(1+x²)`, the `1/((1+|τ|)|τ−γ|)` convolution)
absent from Mathlib and built by hand; everything upstream and downstream of it
is `sorry`-free.
-/

namespace RiemannHypothesis.Xi

open MeasureTheory Complex Filter
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.GuinandWeil

noncomputable instance : Countable XiZeros := xiZeroSet_countable.to_subtype

lemma mellinWindow_vertical_continuous (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) :
    Continuous (fun τ : ℝ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  unfold mellinWindow
  set bound : ℝ → ℝ := fun w => ‖g w‖ * Real.exp ((σ - 1/2) * w) with hbound
  apply MeasureTheory.continuous_of_dominated (bound := bound)
  · intro τ
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (by fun_prop))
  · intro τ
    filter_upwards with w
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hzre : (((σ : ℂ) + (τ : ℂ) * Complex.I - 1/2) * (w : ℂ)).re = (σ - 1/2) * w := by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im]
    rw [hzre]
  · exact (hg_cont.norm.mul (Real.continuous_exp.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hgcs.norm.mul_right)
  · filter_upwards with w
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))

/-- The per-zero integrand of the zero-side swap: the window transform on the
vertical line `Re = σ` times the `ρ`-summand of `ξ′/ξ`'s zero series. -/
noncomputable def zeroTerm (g : ℝ → ℝ) (σ : ℝ) (u : XiZeros) : ℝ → ℂ :=
  fun τ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
    ((xiDivisor u.val : ℂ) *
      (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val))

/-- Each zero term is integrable in `τ`: the window's `C/(1+τ²)` decay against
the bounded factor `1/(s−ρ)+1/ρ` (bounded because the line `Re = σ` avoids the
zero, so `‖s−ρ‖ ≥ |σ−ρ.re| > 0`). -/
lemma zeroTerm_integrable
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : ∀ u : XiZeros, (u.val).re ≠ σ) (u : XiZeros) :
    Integrable (zeroTerm g σ u) := by
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  set δ : ℝ := |σ - (u.val).re| with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact abs_pos.mpr (sub_ne_zero.mpr (hσ u).symm)
  have hsu_ne : ∀ τ : ℝ, (σ : ℂ) + (τ : ℂ) * Complex.I - u.val ≠ 0 := by
    intro τ h
    apply hσ u
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero, mul_one,
      sub_zero, add_zero] at hre
    linarith
  have hden_cont : Continuous (fun τ : ℝ => (xiDivisor u.val : ℂ) *
      (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)) := by
    refine continuous_const.mul (Continuous.add ?_ continuous_const)
    exact Continuous.div continuous_const (by fun_prop) hsu_ne
  have hcont : Continuous (zeroTerm g σ u) :=
    (mellinWindow_vertical_continuous x g hg σ).mul hden_cont
  set Bu : ℝ := ‖(xiDivisor u.val : ℂ)‖ * (1 / δ + 1 / ‖u.val‖) with hBudef
  have hbound : ∀ τ : ℝ, ‖zeroTerm g σ u τ‖ ≤ (C * Bu) / (1 + τ ^ 2) := by
    intro τ
    have hδle : δ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ := by
      have hre : (((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)).re = σ - (u.val).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      calc δ = |(((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)).re| := by rw [hre, hδdef]
        _ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ := Complex.abs_re_le_norm _
    have hden_bd : ‖(xiDivisor u.val : ℂ) *
        (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)‖ ≤ Bu := by
      rw [norm_mul, hBudef]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val‖
          ≤ ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)‖ + ‖(1 : ℂ) / u.val‖ :=
            norm_add_le _ _
        _ = 1 / ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ + 1 / ‖u.val‖ := by
            rw [norm_div, norm_div, norm_one]
        _ ≤ 1 / δ + 1 / ‖u.val‖ :=
            add_le_add (one_div_le_one_div_of_le hδpos hδle) le_rfl
    have hCnn : 0 ≤ C / (1 + τ ^ 2) := le_trans (norm_nonneg _) (hC τ)
    calc ‖zeroTerm g σ u τ‖
        = ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(xiDivisor u.val : ℂ) *
              (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)‖ := by
          simp only [zeroTerm, norm_mul]
      _ ≤ (C / (1 + τ ^ 2)) * Bu :=
          mul_le_mul (hC τ) hden_bd (norm_nonneg _) hCnn
      _ = (C * Bu) / (1 + τ ^ 2) := by ring
  refine Integrable.mono' (g := fun τ => (C * Bu) / (1 + τ ^ 2)) ?_
    hcont.aestronglyMeasurable (ae_of_all _ hbound)
  have hrw : (fun τ : ℝ => (C * Bu) / (1 + τ ^ 2)) = fun τ : ℝ => (C * Bu) * (1 + τ ^ 2)⁻¹ := by
    funext τ; rw [div_eq_mul_inv]
  rw [hrw]
  exact integrable_inv_one_add_sq.const_mul (C * Bu)

/-- **Weighted square-summability with a `log` factor**:
`Σ_ρ m_ρ·log(2+‖ρ‖)/‖ρ‖² < ∞`. The exact dyadic bucket argument of
`xiZeros_summable_divisor_inv_sq`, with the extra `log(2+‖ρ‖) ≤ (σ(ρ)+2)·log 2`
factor per bucket (`σ(ρ) = Nat.log 2 ⌊‖ρ‖⌋₊`), so the comparison series becomes
`Σ (n+2)(n+1)(1/2)ⁿ` (still convergent). This is what the per-zero `L¹`-in-`τ`
estimate of the zero-side swap consumes. -/
theorem xiZeros_summable_divisor_log_inv_sq :
    Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := xi_zeroCount
  obtain ⟨r₀, hr₀pos, hr₀⟩ := exists_xi_zeroFree_ball
  have hnorm_ge : ∀ u : XiZeros, r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  set σf : XiZeros → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : XiZeros, 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : XiZeros, ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  -- the extra log factor: bucket-`n` zeros satisfy `log(2+‖u‖) ≤ (n+2)·log 2`
  have hlogbd : ∀ u : XiZeros,
      Real.log (2 + ‖u.val‖) ≤ ((σf u : ℝ) + 2) * Real.log 2 := by
    intro u
    have hb := hbucket u
    have he1 : (2 : ℝ) ^ (σf u + 1) = (2 : ℝ) ^ σf u * 2 := by rw [pow_add]; norm_num
    have he2 : (2 : ℝ) ^ (σf u + 2) = (2 : ℝ) ^ σf u * 4 := by rw [pow_add]; norm_num
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ σf u := one_le_pow₀ (by norm_num)
    have hle : 2 + ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 2) := by
      rw [he2]; rw [he1] at hb; nlinarith [h1, hb]
    calc Real.log (2 + ‖u.val‖) ≤ Real.log ((2 : ℝ) ^ (σf u + 2)) :=
          Real.log_le_log (by positivity) hle
      _ = ((σf u : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hser : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
    have hb2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs]; norm_num)
    have hb1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have hb0 : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have key := (hb2.add (hb1.mul_left 3)).add (hb0.mul_left 2)
    refine key.congr (fun n => ?_)
    ring
  set T : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n with hTdef
  apply summable_of_sum_le (c := B * (2 * C * (Real.log 2) ^ 2 * T))
    (by
      intro u
      refine div_nonneg (mul_nonneg (xiDivisor_nonneg u.val) ?_) (by positivity)
      exact Real.log_nonneg (by have := norm_nonneg u.val; linarith))
  intro F
  -- the bucket MASS bound at R = 2^(n+1) (identical to the un-logged version)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [xiDivisor_eq_ball_divisor (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor xi (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply divisorSum_le_of_zeros_in_ball hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  have hlog2_nonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ∑ u ∈ F, (xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, (xiDivisor u.val : ℝ) *
          (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hm := xiDivisor_nonneg u.val
        have hstep : Real.log (2 + ‖u.val‖) * (1 / ‖u.val‖ ^ 2)
            ≤ (((σf u : ℝ) + 2) * Real.log 2) * (B * (1/4 : ℝ) ^ σf u) :=
          mul_le_mul (hlogbd u) (hpoint u) (by positivity)
            (mul_nonneg (by positivity) hlog2_nonneg)
        calc (xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2
            = (xiDivisor u.val : ℝ) * (Real.log (2 + ‖u.val‖) * (1 / ‖u.val‖ ^ 2)) := by ring
          _ ≤ (xiDivisor u.val : ℝ) *
              ((((σf u : ℝ) + 2) * Real.log 2) * (B * (1/4 : ℝ) ^ σf u)) :=
              mul_le_mul_of_nonneg_left hstep hm
          _ = (xiDivisor u.val : ℝ) *
              (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) := by ring
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          (xiDivisor u.val : ℝ) * (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
          ∑ u ∈ F.filter (fun u => σf u = n), (xiDivisor u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine mul_le_mul_of_nonneg_left (hmass n) ?_
        exact mul_nonneg (mul_nonneg (by positivity) hlog2_nonneg) (by positivity)
    _ = ∑ n ∈ F.image σf,
          (B * (2 * C * (Real.log 2) ^ 2)) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have h24 : (2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n = 2 * (1/2 : ℝ) ^ n := by
          rw [pow_succ, show ((1/2 : ℝ)) ^ n = (2 * (1/4 : ℝ)) ^ n by norm_num, mul_pow]
          ring
        calc (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
              (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2)
            = B * C * (Real.log 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) *
                ((2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n) := by ring
          _ = B * C * (Real.log 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (2 * (1/2 : ℝ) ^ n) := by
              rw [h24]
          _ = (B * (2 * C * (Real.log 2) ^ 2)) *
                (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by ring
    _ = (B * (2 * C * (Real.log 2) ^ 2)) *
          ∑ n ∈ F.image σf, (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
    _ ≤ (B * (2 * C * (Real.log 2) ^ 2)) * T := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg hBpos.le (mul_nonneg (mul_nonneg (by norm_num) hCpos.le) (sq_nonneg _)))
        rw [hTdef]
        exact hser.sum_le_tsum _ (fun n _ => by positivity)
    _ = B * (2 * C * (Real.log 2) ^ 2 * T) := by ring

/-- Pointwise majorization skeleton for the window–pole integrand: a quotient of
norms `M·S/(D·R)` is dominated by the elementary envelope once each factor is
bounded (`M ≤ C/t₂`, `S ≤ σ+|τ|`) and the denominator is bounded below through the
`√2`-diagonal estimate `Dp/√2 ≤ D`. -/
private lemma windowPole_pointwise {M S D R C sig aτ Dp t2 : ℝ}
    (hM : M ≤ C / t2) (hSnn : 0 ≤ S) (hS : S ≤ sig + aτ)
    (hD : Dp / Real.sqrt 2 ≤ D) (hDp : 0 < Dp) (hR : 0 < R) (ht2 : 0 < t2)
    (hCnn : 0 ≤ C) (hsig : 0 ≤ sig + aτ) :
    M * S / (D * R) ≤ Real.sqrt 2 * C * (sig + aτ) / (t2 * Dp * R) := by
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hnum : 0 ≤ C / t2 * (sig + aτ) := by positivity
  calc M * S / (D * R)
      ≤ (C / t2) * (sig + aτ) / (D * R) := by gcongr
    _ ≤ (C / t2) * (sig + aτ) / ((Dp / Real.sqrt 2) * R) :=
        div_le_div_of_nonneg_left hnum (by positivity) (by nlinarith [hR.le, hD])
    _ = Real.sqrt 2 * C * (sig + aτ) / (t2 * Dp * R) := by field_simp

/-- The explicit elementary envelope dominating the window–pole integrand on the
line `Re = σ`: `√2·C·(σ+|τ|)` over `(1+τ²)·((σ−ρ.re)+|τ−ρ.im|)·‖ρ‖`. It absorbs the
window decay constant `C` (`‖M_g‖ ≤ C/(1+τ²)`), the growth `‖s‖ ≤ σ+|τ|`, and the
`√2`-diagonal lower bound on `‖s−ρ‖`. -/
noncomputable def windowPoleMajorant (C σ : ℝ) (ρ : ℂ) (τ : ℝ) : ℝ :=
  Real.sqrt 2 * C * (σ + |τ|) /
    ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)

/-- `|re z| + |im z| ≤ √2 · ‖z‖` (reverse Cauchy–Schwarz diagonal bound). A standalone
copy of the inline fact already used in `window_pole_integral_bound`'s `hkey`, needed
again for the separation-vs-norm comparisons below. -/
private lemma abs_re_add_abs_im_le_sqrt_two_mul_norm (z : ℂ) :
    |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have hL : (0 : ℝ) ≤ |z.re| + |z.im| := by positivity
  have hRnn : (0 : ℝ) ≤ Real.sqrt 2 * ‖z‖ := by positivity
  have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, add_sq_le (a := |z.re|) (b := |z.im|)]
  calc |z.re| + |z.im| = Real.sqrt ((|z.re| + |z.im|) ^ 2) := (Real.sqrt_sq hL).symm
    _ ≤ Real.sqrt ((Real.sqrt 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖z‖ := Real.sqrt_sq hRnn

/-- **Separation lower bound.** `‖ρ‖ ≤ 2·((σ−ρ.re) + |ρ.im|)`, given `ρ.re < 1 < σ` and
`‖ρ‖ ≥ 2`. Case split on the sign of `ρ.re`: if `ρ.re ≤ 0` then `σ - ρ.re ≥ |ρ.re|`, so
the separation already dominates `‖ρ‖` outright (no factor of 2 needed); if `0 < ρ.re < 1`
then `‖ρ‖ ≥ 2` forces `ρ.im² > 3`, which together with `σ - ρ.re > σ - 1 > 0` swamps the
`ρ.re < 1` deficit. -/
private lemma windowPole_norm_le_two_mul_sep {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρre : ρ.re < 1) (hρnorm : 2 ≤ ‖ρ‖) :
    ‖ρ‖ ≤ 2 * ((σ - ρ.re) + |ρ.im|) := by
  rcases le_total ρ.re 0 with h | h
  · have ha : |ρ.re| ≤ σ - ρ.re := by rw [abs_of_nonpos h]; linarith
    have hle : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    have hnn : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
    linarith
  · have hRsq : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
      rw [← Complex.sq_norm_sub_sq_re ρ]; ring
    have hR2 : (4 : ℝ) ≤ ‖ρ‖ ^ 2 := by nlinarith [hρnorm]
    have hgamma_sq : (3 : ℝ) < ρ.im ^ 2 := by nlinarith [hRsq, hR2, h, hρre]
    have habs : |ρ.im| ^ 2 = ρ.im ^ 2 := sq_abs ρ.im
    have hnorm_nonneg : (0 : ℝ) ≤ ‖ρ‖ := norm_nonneg _
    have hRHS_nonneg : (0 : ℝ) ≤ 2 * ((σ - ρ.re) + |ρ.im|) := by
      have := abs_nonneg ρ.im; linarith
    have hsq_goal : ‖ρ‖ ^ 2 ≤ (2 * ((σ - ρ.re) + |ρ.im|)) ^ 2 := by
      nlinarith [hRsq, hgamma_sq, habs, h, hρre, hσ, abs_nonneg ρ.im,
        mul_nonneg (show (0:ℝ) ≤ σ - ρ.re by linarith) (abs_nonneg ρ.im)]
    calc ‖ρ‖ = Real.sqrt (‖ρ‖ ^ 2) := (Real.sqrt_sq hnorm_nonneg).symm
      _ ≤ Real.sqrt ((2 * ((σ - ρ.re) + |ρ.im|)) ^ 2) := Real.sqrt_le_sqrt hsq_goal
      _ = 2 * ((σ - ρ.re) + |ρ.im|) := Real.sqrt_sq hRHS_nonneg

/-- **Separation upper bound.** `(σ−ρ.re) + |ρ.im| ≤ (σ/2 + √2)·‖ρ‖`, given `‖ρ‖ ≥ 2`
(no hypothesis on `ρ.re`'s sign needed): `σ - ρ.re ≤ σ + |ρ.re|` always, and
`|ρ.re| + |ρ.im| ≤ √2·‖ρ‖`. -/
private lemma windowPole_sep_le_const_mul_norm {σ : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρnorm : 2 ≤ ‖ρ‖) :
    (σ - ρ.re) + |ρ.im| ≤ (σ / 2 + Real.sqrt 2) * ‖ρ‖ := by
  have h1 : (σ - ρ.re) + |ρ.im| ≤ σ + (|ρ.re| + |ρ.im|) := by
    have : -ρ.re ≤ |ρ.re| := neg_le_abs _
    linarith
  have h2 : |ρ.re| + |ρ.im| ≤ Real.sqrt 2 * ‖ρ‖ :=
    abs_re_add_abs_im_le_sqrt_two_mul_norm ρ
  have h3 : σ ≤ (σ / 2) * ‖ρ‖ := by
    have hh := mul_le_mul_of_nonneg_left hρnorm (by linarith : (0 : ℝ) ≤ σ / 2)
    nlinarith [hh]
  nlinarith [h1, h2, h3]

/-- **Collapse inequality**: `(σ+|τ|)/(1+τ²) ≤ 2σ/(1+|τ|)` for `σ ≥ 1`. Cross-multiplied
this is the quadratic `(2σ-1)t² - (σ+1)t + σ ≥ 0` in `t = |τ|`; completing the square,
`4(2σ-1)·[(2σ-1)t²-(σ+1)t+σ] = (2(2σ-1)t-(σ+1))² + (7σ+1)(σ-1) ≥ 0`. -/
private lemma windowPole_collapse_ineq {σ : ℝ} (hσ : 1 ≤ σ) (τ : ℝ) :
    (σ + |τ|) / (1 + τ ^ 2) ≤ 2 * σ / (1 + |τ|) := by
  have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have h1t : (0 : ℝ) < 1 + |τ| := by positivity
  rw [div_le_div_iff₀ ht2 h1t]
  set t : ℝ := |τ| with htdef
  have habs : t ^ 2 = τ ^ 2 := by rw [htdef]; exact sq_abs τ
  have htnn : (0 : ℝ) ≤ t := abs_nonneg τ
  have hpos : (0 : ℝ) < 4 * (2 * σ - 1) := by linarith
  have hkey : 4 * (2 * σ - 1) * ((2 * σ - 1) * t ^ 2 - (σ + 1) * t + σ)
      = (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 + (7 * σ + 1) * (σ - 1) := by ring
  have hnn : (0 : ℝ) ≤ (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 + (7 * σ + 1) * (σ - 1) := by
    have h1 : (0 : ℝ) ≤ (2 * (2 * σ - 1) * t - (σ + 1)) ^ 2 := sq_nonneg _
    have h2 : (0 : ℝ) ≤ (7 * σ + 1) * (σ - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hX : (0 : ℝ) ≤ (2 * σ - 1) * t ^ 2 - (σ + 1) * t + σ := by nlinarith [hkey, hnn, hpos]
  nlinarith [hX, habs]

/-- Elementary partial-fraction identity: `1/(xy) = (1/(x+y))·(x⁻¹+y⁻¹)` for `x,y>0`.
The workhorse behind every exact antiderivative computation below (both the middle-piece
partial fraction and the tail majorant). -/
private lemma inv_mul_eq_const_mul_add_inv (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1 : ℝ) / (x * y) = (1 / (x + y)) * (x⁻¹ + y⁻¹) := by
  have hxn : x ≠ 0 := hx.ne'
  have hyn : y ≠ 0 := hy.ne'
  have hDn : x + y ≠ 0 := by positivity
  field_simp
  ring

/-- **The middle-piece exact value.** On `τ ∈ [min 0 γ, max 0 γ]` (the interval between `0`
and `γ`), `|τ| + |τ-γ| = |γ|` is constant, so `(1+|τ|)+(a+|τ-γ|) = 1+a+|γ|` is constant and
`inv_mul_eq_const_mul_add_inv` collapses the integrand to a sum of two elementary logs.
Both signs of `γ` give the same closed form via `log(1+|γ|)` and `log(1+|γ|/a)`. -/
private lemma windowPole_middle_integral_eq (a γ : ℝ) (ha : 0 < a) :
    IntegrableOn (fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) (Set.Ioc (min 0 γ) (max 0 γ)) ∧
    ∫ τ in (min 0 γ)..(max 0 γ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
  have hval : ∫ τ in (min 0 γ)..(max 0 γ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
    rcases le_total 0 γ with hγ | hγ
    · rw [min_eq_left hγ, max_eq_right hγ, abs_of_nonneg hγ]
      have heq : ∀ τ ∈ Set.uIcc (0 : ℝ) γ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
          = (1 / (1 + a + γ)) * ((1 + τ)⁻¹ + (a + γ - τ)⁻¹) := by
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        rw [abs_of_nonneg hτ.1, abs_of_nonpos (by linarith [hτ.2] : τ - γ ≤ 0), neg_sub,
          show a + (γ - τ) = a + γ - τ by ring]
        have hx : (0 : ℝ) < 1 + τ := by linarith [hτ.1]
        have hy : (0 : ℝ) < a + γ - τ := by linarith [hτ.2]
        rw [inv_mul_eq_const_mul_add_inv _ _ hx hy, show (1 + τ) + (a + γ - τ) = 1 + a + γ by ring]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcont1 : ContinuousOn (fun τ : ℝ => (1 + τ)⁻¹) (Set.uIcc (0 : ℝ) γ) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.1])
      have hcont2 : ContinuousOn (fun τ : ℝ => (a + γ - τ)⁻¹) (Set.uIcc (0 : ℝ) γ) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.2])
      have hi1 : ∫ τ in (0 : ℝ)..γ, (1 + τ)⁻¹ = Real.log (1 + γ) := by
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) γ,
            HasDerivAt (fun x => Real.log (1 + x)) ((1 + τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < 1 + τ := by linarith [hτ.1]
          have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 τ := (hasDerivAt_id τ).const_add 1
          have h2 : HasDerivAt Real.log (1 + τ)⁻¹ (1 + τ) := Real.hasDerivAt_log hpos.ne'
          exact (h2.comp τ h1).congr_deriv (by simp)
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable
        simpa using this
      have hi2 : ∫ τ in (0 : ℝ)..γ, (a + γ - τ)⁻¹ = Real.log (1 + γ / a) := by
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) γ,
            HasDerivAt (fun x => -Real.log (a + γ - x)) ((a + γ - τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < a + γ - τ := by linarith [hτ.2]
          have h1 : HasDerivAt (fun x : ℝ => a + γ - x) (-1) τ :=
            (hasDerivAt_id τ).const_sub (a + γ)
          have h2 : HasDerivAt Real.log (a + γ - τ)⁻¹ (a + γ - τ) := Real.hasDerivAt_log hpos.ne'
          have h3 := (h2.comp τ h1).neg
          exact h3.congr_deriv (by ring)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
        rw [show a + γ - γ = a by ring, show a + γ - 0 = a + γ by ring] at heval
        rw [heval, show (-Real.log a - -Real.log (a + γ)) = Real.log (a + γ) - Real.log a by ring,
          ← Real.log_div (by positivity) ha.ne', show (a + γ) / a = 1 + γ / a by field_simp]
      rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable, hi1, hi2]
    · rw [min_eq_right hγ, max_eq_left hγ, abs_of_nonpos hγ,
        show (1 : ℝ) + -γ = 1 - γ by ring, show (-γ) / a = -(γ / a) by ring,
        show (1 : ℝ) + -(γ / a) = 1 - γ / a by ring, show (1 : ℝ) + a + -γ = 1 + a - γ by ring]
      have heq : ∀ τ ∈ Set.uIcc γ (0 : ℝ), (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))
          = (1 / (1 + a - γ)) * ((1 - τ)⁻¹ + (a + τ - γ)⁻¹) := by
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        rw [abs_of_nonpos hτ.2, abs_of_nonneg (by linarith [hτ.1] : (0 : ℝ) ≤ τ - γ),
          show a + (τ - γ) = a + τ - γ by ring, show (1 : ℝ) + -τ = 1 - τ by ring]
        have hx : (0 : ℝ) < 1 - τ := by linarith [hτ.2]
        have hy : (0 : ℝ) < a + τ - γ := by linarith [hτ.1]
        rw [inv_mul_eq_const_mul_add_inv _ _ hx hy, show (1 - τ) + (a + τ - γ) = 1 + a - γ by ring]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
      have hcont1 : ContinuousOn (fun τ : ℝ => (1 - τ)⁻¹) (Set.uIcc γ (0 : ℝ)) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.2])
      have hcont2 : ContinuousOn (fun τ : ℝ => (a + τ - γ)⁻¹) (Set.uIcc γ (0 : ℝ)) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro τ hτ
        rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
        exact ne_of_gt (by linarith [hτ.1])
      have hi1 : ∫ τ in γ..(0 : ℝ), (1 - τ)⁻¹ = Real.log (1 - γ) := by
        have hderiv : ∀ τ ∈ Set.uIcc γ (0 : ℝ),
            HasDerivAt (fun x => -Real.log (1 - x)) ((1 - τ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < 1 - τ := by linarith [hτ.2]
          have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) τ := (hasDerivAt_id τ).const_sub 1
          have h2 : HasDerivAt Real.log (1 - τ)⁻¹ (1 - τ) := Real.hasDerivAt_log hpos.ne'
          have h3 := (h2.comp τ h1).neg
          exact h3.congr_deriv (by ring)
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable
        rw [show (1 : ℝ) - 0 = 1 by ring, Real.log_one] at heval
        rw [heval]; ring
      have hi2 : ∫ τ in γ..(0 : ℝ), (a + τ - γ)⁻¹ = Real.log (1 - γ / a) := by
        have hderiv : ∀ τ ∈ Set.uIcc γ (0 : ℝ),
            HasDerivAt (fun x => Real.log (a + x - γ)) ((a + τ - γ)⁻¹) τ := by
          intro τ hτ
          rw [Set.uIcc_of_le hγ, Set.mem_Icc] at hτ
          have hpos : (0 : ℝ) < a + τ - γ := by linarith [hτ.1]
          have h1 : HasDerivAt (fun x : ℝ => a + x - γ) 1 τ :=
            ((hasDerivAt_id τ).const_add a).sub_const γ
          have h2 : HasDerivAt Real.log (a + τ - γ)⁻¹ (a + τ - γ) := Real.hasDerivAt_log hpos.ne'
          refine (h2.comp τ h1).congr_deriv ?_
          simp
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
        rw [show a + (0 : ℝ) - γ = a - γ by ring, show a + γ - γ = a by ring] at heval
        rw [heval, ← Real.log_div (by linarith) ha.ne', show (a - γ) / a = 1 - γ / a by field_simp]
      rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable, hi1, hi2]
  refine ⟨?_, hval⟩
  have hcont : ContinuousOn (fun τ : ℝ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)))
      (Set.Icc (min 0 γ) (max 0 γ)) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ _
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    have h1t : (0 : ℝ) < 1 + |τ| := by positivity
    positivity
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- **The tail majorant integral (ordered form).** For `c,p,q` real with `0<p≤q`, the
"double-pole" tail `1/((τ-c+p)(τ-c+q))` on `Set.Ioi c` is integrable with integral
`≤ (1/q)·(log(1+q/p)+1)`: split at `c+q` into the finite piece (dominated by
`1/(q(τ-c+p))`, exact log via `inv_mul_eq_const_mul_add_inv`'s antiderivative) and the
far tail (dominated by `1/(τ-c)²`, exact value `1/q` via FTC on `Ioi`). -/
private lemma windowPole_tail_integral_bound (c p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) :
    IntegrableOn (fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q))) (Set.Ioi c) ∧
    ∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + p) * (τ - c + q))
      ≤ (1 / q) * (Real.log (1 + q / p) + 1) := by
  have hq : (0 : ℝ) < q := lt_of_lt_of_le hp hpq
  set f : ℝ → ℝ := fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q)) with hfdef
  have hden_pos : ∀ τ, c ≤ τ → 0 < (τ - c + p) * (τ - c + q) := by
    intro τ hτ
    have h1 : 0 < τ - c + p := by linarith
    have h2 : 0 < τ - c + q := by linarith
    positivity
  have hcont : ContinuousOn f (Set.Ici c) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ hτ
    exact (hden_pos τ hτ).ne'
  have hsplit : Set.Ioc c (c + q) ∪ Set.Ioi (c + q) = Set.Ioi c :=
    Set.Ioc_union_Ioi_eq_Ioi (by linarith)
  -- Piece 1: the finite near piece `[c, c+q]`, dominated by `1/(q(τ-c+p))`.
  have hI1 : IntegrableOn f (Set.Ioc c (c + q)) :=
    ((hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hbound1 : ∀ τ, c ≤ τ → f τ ≤ 1 / (q * (τ - c + p)) := by
    intro τ hτ
    have h1 : 0 < τ - c + p := by linarith
    have h2 : q ≤ τ - c + q := by linarith
    have hle : q * (τ - c + p) ≤ (τ - c + p) * (τ - c + q) := by nlinarith [h1.le]
    show (1 : ℝ) / ((τ - c + p) * (τ - c + q)) ≤ 1 / (q * (τ - c + p))
    exact one_div_le_one_div_of_le (by positivity) hle
  have hmaj1cont : ContinuousOn (fun τ : ℝ => 1 / (q * (τ - c + p))) (Set.Ici c) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro τ hτ
    have : 0 < τ - c + p := by simp only [Set.mem_Ici] at hτ; linarith
    positivity
  have hImaj1 : IntegrableOn (fun τ : ℝ => 1 / (q * (τ - c + p))) (Set.Ioc c (c + q)) :=
    ((hmaj1cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hival1 : ∫ τ in c..(c + q), (τ - c + p)⁻¹ = Real.log (1 + q / p) := by
    have heq : (fun τ : ℝ => (τ - c + p)⁻¹) = (fun τ : ℝ => (τ + (p - c))⁻¹) := by
      funext τ; congr 1; ring
    rw [heq, intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (p - c)]
    have harg1 : c + (p - c) = p := by ring
    have harg2 : c + q + (p - c) = p + q := by ring
    rw [harg1, harg2]
    have hmem : (0 : ℝ) ∉ Set.uIcc p (p + q) := by
      rw [Set.uIcc_of_le (by linarith : p ≤ p + q), Set.mem_Icc]
      push_neg; intro h; linarith
    rw [integral_inv hmem, show (p + q) / p = 1 + q / p by field_simp]
  have hpiece1_le : ∫ τ in Set.Ioc c (c + q), f τ ≤ (1 / q) * Real.log (1 + q / p) := by
    have hstep : ∫ τ in Set.Ioc c (c + q), f τ ≤ ∫ τ in Set.Ioc c (c + q), 1 / (q * (τ - c + p)) := by
      apply setIntegral_mono_on hI1 hImaj1 measurableSet_Ioc
      intro τ hτ
      exact hbound1 τ hτ.1.le
    refine hstep.trans_eq ?_
    have heqm : (fun τ : ℝ => 1 / (q * (τ - c + p))) = fun τ : ℝ => (1 / q) * (τ - c + p)⁻¹ := by
      funext τ; rw [one_div, mul_inv, one_div]
    rw [heqm, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by linarith : c ≤ c + q), hival1]
  -- Piece 2: the far tail beyond `c+q`, dominated by `1/(τ-c)²`.
  have hderiv2 : ∀ τ ∈ Set.Ici (c + q), HasDerivAt (fun x => -(x - c)⁻¹) (((τ - c) ^ 2)⁻¹) τ := by
    intro τ hτ
    have hpos : 0 < τ - c := by simp only [Set.mem_Ici] at hτ; linarith
    have hne : τ - c ≠ 0 := hpos.ne'
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-((τ - c) ^ 2)⁻¹) (τ - c) := hasDerivAt_inv hne
    have h2 : HasDerivAt (fun x : ℝ => x - c) 1 τ := (hasDerivAt_id τ).sub_const c
    have h3 := h1.comp τ h2
    have h4 := h3.neg
    exact h4.congr_deriv (by ring)
  have htendsto : Filter.Tendsto (fun x : ℝ => -(x - c)⁻¹) Filter.atTop (nhds 0) := by
    have hh : Filter.Tendsto (fun x : ℝ => (x - c)⁻¹) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.comp tendsto_inv_atTop_zero
      exact tendsto_atTop_add_const_right Filter.atTop (-c) tendsto_id
    simpa using hh.neg
  have hpos2 : ∀ τ ∈ Set.Ioi (c + q), (0 : ℝ) ≤ ((τ - c) ^ 2)⁻¹ := by
    intro τ _; positivity
  have hival2 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv2 hpos2 htendsto
  have hImaj2 := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv2 hpos2 htendsto
  have heq2val : -(c + q - c)⁻¹ = -(q⁻¹) := by rw [show c + q - c = q by ring]
  rw [heq2val] at hival2
  have hval2 : ∫ τ in Set.Ioi (c + q), ((τ - c) ^ 2)⁻¹ = 1 / q := by rw [hival2]; ring
  have hbound2 : ∀ τ, c < τ → f τ ≤ ((τ - c) ^ 2)⁻¹ := by
    intro τ hτ
    have h1 : 0 < τ - c := by linarith
    have h2 : τ - c ≤ τ - c + p := by linarith
    have h3 : τ - c ≤ τ - c + q := by linarith
    have hle : (τ - c) * (τ - c) ≤ (τ - c + p) * (τ - c + q) := mul_le_mul h2 h3 h1.le (by linarith)
    show (1 : ℝ) / ((τ - c + p) * (τ - c + q)) ≤ ((τ - c) ^ 2)⁻¹
    have h := one_div_le_one_div_of_le (mul_pos h1 h1) hle
    simpa [sq, one_div] using h
  have hsub : Set.Ioi (c + q) ⊆ Set.Ici c := by
    intro τ hτ
    simp only [Set.mem_Ioi] at hτ
    simp only [Set.mem_Ici]
    linarith
  have hmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi (c + q))) :=
    (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hI2 : IntegrableOn f (Set.Ioi (c + q)) := by
    apply MeasureTheory.Integrable.mono' hImaj2 hmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hcq : c < τ := by simp only [Set.mem_Ioi] at hτ; linarith
    have hfnn : (0 : ℝ) ≤ f τ := by
      show (0 : ℝ) ≤ 1 / ((τ - c + p) * (τ - c + q))
      exact div_nonneg zero_le_one (hden_pos τ hcq.le).le
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    exact hbound2 τ hcq
  have hpiece2_le : ∫ τ in Set.Ioi (c + q), f τ ≤ 1 / q := by
    rw [← hval2]
    apply setIntegral_mono_on hI2 hImaj2 measurableSet_Ioi
    intro τ hτ
    have hcq : c < τ := by simp only [Set.mem_Ioi] at hτ; linarith
    exact hbound2 τ hcq
  refine ⟨?_, ?_⟩
  · rw [← hsplit]; exact hI1.union hI2
  · rw [← hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2]
    have hfin : (1 / q) * (Real.log (1 + q / p) + 1) = (1 / q) * Real.log (1 + q / p) + 1 / q := by
      ring
    rw [hfin]
    exact add_le_add hpiece1_le hpiece2_le

/-- **The tail majorant integral (symmetric form).** Removes the `p ≤ q` ordering
requirement from `windowPole_tail_integral_bound` by applying it to whichever of `p,q`
is smaller and crudely re-bounding: `1/max(p,q) ≤ 2/(p+q)` and
`log(1+min(p,q)⁻¹·max(p,q)) ≤ log(1+(p+q)/min(p,q))`. -/
private lemma windowPole_tail_integral_bound' (c p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun τ => (1 : ℝ) / ((τ - c + p) * (τ - c + q))) (Set.Ioi c) ∧
    ∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + p) * (τ - c + q))
      ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / (min p q)) + 1) := by
  rcases le_total p q with h | h
  · obtain ⟨hI, hB⟩ := windowPole_tail_integral_bound c p q hp h
    refine ⟨hI, hB.trans ?_⟩
    rw [min_eq_left h]
    have hfrac_le : (1 : ℝ) / q ≤ 2 / (p + q) := by
      rw [div_le_div_iff₀ hq (by linarith)]; linarith
    have hlog_le : Real.log (1 + q / p) ≤ Real.log (1 + (p + q) / p) := by
      apply Real.log_le_log (by positivity)
      have : q / p ≤ (p + q) / p := by rw [div_le_div_iff₀ hp hp]; nlinarith
      linarith
    have hpos1 : (0 : ℝ) ≤ Real.log (1 + q / p) + 1 := by
      have hh : (1 : ℝ) ≤ 1 + q / p := le_add_of_nonneg_right (by positivity)
      have := Real.log_nonneg hh
      linarith
    calc (1 / q) * (Real.log (1 + q / p) + 1) ≤ (2 / (p + q)) * (Real.log (1 + q / p) + 1) :=
          mul_le_mul_of_nonneg_right hfrac_le hpos1
      _ ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / p) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  · obtain ⟨hI, hB⟩ := windowPole_tail_integral_bound c q p hq h
    have hIeq : (fun τ : ℝ => (1 : ℝ) / ((τ - c + p) * (τ - c + q)))
        = (fun τ => (1 : ℝ) / ((τ - c + q) * (τ - c + p))) := by
      funext τ; ring_nf
    rw [hIeq]
    refine ⟨hI, ?_⟩
    have hBeq : (∫ τ in Set.Ioi c, (1 : ℝ) / ((τ - c + q) * (τ - c + p)))
        ≤ (1 / p) * (Real.log (1 + p / q) + 1) := hB
    refine hBeq.trans ?_
    rw [min_eq_right h]
    have hfrac_le : (1 : ℝ) / p ≤ 2 / (p + q) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hlog_le : Real.log (1 + p / q) ≤ Real.log (1 + (p + q) / q) := by
      apply Real.log_le_log (by positivity)
      have : p / q ≤ (p + q) / q := by rw [div_le_div_iff₀ hq hq]; nlinarith
      linarith
    have hpos1 : (0 : ℝ) ≤ Real.log (1 + p / q) + 1 := by
      have hh : (1 : ℝ) ≤ 1 + p / q := le_add_of_nonneg_right (by positivity)
      have := Real.log_nonneg hh
      linarith
    calc (1 / p) * (Real.log (1 + p / q) + 1) ≤ (2 / (p + q)) * (Real.log (1 + p / q) + 1) :=
          mul_le_mul_of_nonneg_right hfrac_le hpos1
      _ ≤ (2 / (p + q)) * (Real.log (1 + (p + q) / q) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith

/-- **Reflection transfer of integrability**: if `f∘neg` is integrable on `Ioi (-lo)`
then `f` is integrable on `Iic lo`, via the measure-preserving embedding `x ↦ -x`. -/
private lemma integrableOn_Iic_of_integrableOn_Ioi_comp_neg (lo : ℝ) (f : ℝ → ℝ)
    (h : IntegrableOn (fun x => f (-x)) (Set.Ioi (-lo))) :
    IntegrableOn f (Set.Iic lo) := by
  have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap : (MeasureTheory.volume : MeasureTheory.Measure ℝ).map (fun x => -x)
      = MeasureTheory.volume := MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume
  have hiff := @MeasurableEmbedding.integrableOn_map_iff ℝ ℝ ℝ _ _ _ _
    (fun x => -x) hA f MeasureTheory.volume (Set.Iic lo)
  rw [hmap] at hiff
  rw [hiff]
  have hpreim : (fun x : ℝ => -x) ⁻¹' (Set.Iic lo) = Set.Ici (-lo) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpreim]
  show IntegrableOn (fun x => f (-x)) (Set.Ici (-lo))
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact h

/-- **The window-pole envelope `G`, integrated over the whole line.** Splits `ℝ` at
`lo := min 0 γ` and `hi := max 0 γ` into the left tail (reflected onto `windowPole_tail_
integral_bound'` via `integral_comp_neg_Iic`), the middle piece (`windowPole_middle_
integral_eq`), and the right tail (`windowPole_tail_integral_bound'` directly). Both tails
share the exact identity `(1+hi)+(a+hi-γ) = (1-lo)+(a+γ-lo) = 1+a+|γ|`. -/
private lemma windowPole_G_integral_bound (a γ : ℝ) (ha : 0 < a) :
    Integrable (fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) ∧
    (∫ τ : ℝ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)))
      ≤ (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        + (2 / ((1 + max 0 γ) + (a + max 0 γ - γ))) *
            (Real.log (1 + ((1 + max 0 γ) + (a + max 0 γ - γ)) / (min (1 + max 0 γ) (a + max 0 γ - γ))) + 1)
        + (2 / ((1 - min 0 γ) + (a + γ - min 0 γ))) *
            (Real.log (1 + ((1 - min 0 γ) + (a + γ - min 0 γ)) / (min (1 - min 0 γ) (a + γ - min 0 γ))) + 1) := by
  set lo : ℝ := min 0 γ with hlodef
  set hi : ℝ := max 0 γ with hidef
  have hlohi : lo ≤ hi := min_le_max
  have hhi0 : (0 : ℝ) ≤ hi := hidef ▸ le_max_left 0 γ
  have hhiγ : γ ≤ hi := hidef ▸ le_max_right 0 γ
  have hlo0 : lo ≤ (0 : ℝ) := hlodef ▸ min_le_left 0 γ
  have hloγ : lo ≤ γ := hlodef ▸ min_le_right 0 γ
  set G : ℝ → ℝ := fun τ => (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|)) with hGdef
  -- Right tail
  have hRp : (0 : ℝ) < 1 + hi := by linarith
  have hRq : (0 : ℝ) < a + hi - γ := by linarith
  obtain ⟨hRI, hRB⟩ := windowPole_tail_integral_bound' hi (1 + hi) (a + hi - γ) hRp hRq
  have hReq : (fun τ : ℝ => (1 : ℝ) / ((τ - hi + (1 + hi)) * (τ - hi + (a + hi - γ))))
      =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioi hi))] G := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    simp only [Set.mem_Ioi] at hτ
    have hτ0 : (0 : ℝ) ≤ τ := by linarith
    show (1 : ℝ) / ((τ - hi + (1 + hi)) * (τ - hi + (a + hi - γ))) = 1 / ((1 + |τ|) * (a + |τ - γ|))
    rw [abs_of_nonneg hτ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ τ - γ)]
    congr 2 <;> ring
  have hGI_right : IntegrableOn G (Set.Ioi hi) := by
    rw [IntegrableOn, ← MeasureTheory.integrable_congr hReq]; exact hRI
  have hGB_right : ∫ τ in Set.Ioi hi, G τ
      ≤ (2 / ((1 + hi) + (a + hi - γ))) * (Real.log (1 + ((1 + hi) + (a + hi - γ)) / (min (1 + hi) (a + hi - γ))) + 1) := by
    rw [← MeasureTheory.integral_congr_ae hReq]; exact hRB
  -- Left tail (via reflection)
  have hLp : (0 : ℝ) < 1 - lo := by linarith
  have hLq : (0 : ℝ) < a + γ - lo := by linarith
  obtain ⟨hLI, hLB⟩ := windowPole_tail_integral_bound' (-lo) (1 - lo) (a + γ - lo) hLp hLq
  have hrefl : ∫ τ in Set.Iic lo, G τ = ∫ x in Set.Ioi (-lo), G (-x) := by
    have h := integral_comp_neg_Iic lo (fun x : ℝ => G (-x))
    simpa using h
  have hGmx_eq : (fun x : ℝ => G (-x))
      =ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioi (-lo)))]
      (fun x : ℝ => (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Set.mem_Ioi] at hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hxγ : (0 : ℝ) ≤ x + γ := by linarith
    show G (-x) = (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))
    show (1 : ℝ) / ((1 + |(-x)|) * (a + |(-x) - γ|))
        = (1 : ℝ) / ((x - (-lo) + (1 - lo)) * (x - (-lo) + (a + γ - lo)))
    rw [abs_neg, abs_of_nonneg hx0, show -x - γ = -(x + γ) by ring, abs_neg, abs_of_nonneg hxγ]
    congr 2 <;> ring
  have hGI_reflected : IntegrableOn (fun x : ℝ => G (-x)) (Set.Ioi (-lo)) := by
    rw [IntegrableOn, MeasureTheory.integrable_congr hGmx_eq]; exact hLI
  have hGI_left : IntegrableOn G (Set.Iic lo) :=
    integrableOn_Iic_of_integrableOn_Ioi_comp_neg lo G hGI_reflected
  have hGB_left : ∫ τ in Set.Iic lo, G τ
      ≤ (2 / ((1 - lo) + (a + γ - lo))) * (Real.log (1 + ((1 - lo) + (a + γ - lo)) / (min (1 - lo) (a + γ - lo))) + 1) := by
    rw [hrefl, MeasureTheory.integral_congr_ae hGmx_eq]; exact hLB
  -- Middle piece
  obtain ⟨hMI, hMV⟩ := windowPole_middle_integral_eq a γ ha
  have hMI' : IntegrableOn G (Set.Ioc lo hi) := hMI
  have hMV' : ∫ τ in Set.Ioc lo hi, G τ
      = (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) := by
    rw [← intervalIntegral.integral_of_le hlohi]; exact hMV
  -- Combine
  have hset1 : Set.Iic lo ∪ Set.Ioc lo hi = Set.Iic hi := Set.Iic_union_Ioc_eq_Iic hlohi
  have hset2 : Set.Iic hi ∪ Set.Ioi hi = Set.univ := Set.Iic_union_Ioi
  have hGI_below : IntegrableOn G (Set.Iic hi) := by rw [← hset1]; exact hGI_left.union hMI'
  have hGI_univ : IntegrableOn G Set.univ := by rw [← hset2]; exact hGI_below.union hGI_right
  have hGintegrable : Integrable G := MeasureTheory.integrableOn_univ.mp hGI_univ
  refine ⟨hGintegrable, ?_⟩
  have hval_below : (∫ τ in Set.Iic hi, G τ)
      = (∫ τ in Set.Iic lo, G τ) + ∫ τ in Set.Ioc lo hi, G τ := by
    rw [← hset1,
      setIntegral_union (Set.Iic_disjoint_Ioc (le_refl lo)) measurableSet_Ioc hGI_left hMI']
  have hval_univ : (∫ τ : ℝ, G τ) = (∫ τ in Set.Iic hi, G τ) + ∫ τ in Set.Ioi hi, G τ := by
    rw [← MeasureTheory.setIntegral_univ, ← hset2,
      setIntegral_union (Set.Iic_disjoint_Ioi (le_refl hi)) measurableSet_Ioi hGI_below hGI_right]
  rw [hval_univ, hval_below, hMV']
  linarith [hGB_left, hGB_right]

/-- **The `log(1+x)` growth bound**: if `0 ≤ x ≤ c(2+R)` then `log(1+x) ≤ (1+log(1+c)/log 2)
·log(2+R)`, uniformly (the constant depends on `c` only). Reused for every log term below
(`log(1+|γ|)`, `log(1+|γ|/a)`, `log(1+D/m₀)`) by exhibiting the right linear-in-`R` bound `c`. -/
private lemma log_one_add_le_of_le (x R c : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hxle : x ≤ c * (2 + R)) :
    Real.log (1 + x) ≤ (1 + Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by
  have h2R : (0 : ℝ) < 2 + R := by linarith
  have hstep1 : (1 : ℝ) + x ≤ (1 + c) * (2 + R) := by nlinarith [hxle]
  have hstep2 : Real.log (1 + x) ≤ Real.log ((1 + c) * (2 + R)) :=
    Real.log_le_log (by linarith) hstep1
  have hstep3 : Real.log ((1 + c) * (2 + R)) = Real.log (1 + c) + Real.log (2 + R) :=
    Real.log_mul (by linarith) (by linarith)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1c_nonneg : (0 : ℝ) ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hratio_ge1 : (1 : ℝ) ≤ Real.log (2 + R) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hkey : Real.log (1 + c) ≤ (Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by
    have heq : (Real.log (1 + c) / Real.log 2) * Real.log (2 + R)
        = Real.log (1 + c) * (Real.log (2 + R) / Real.log 2) := by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hratio_ge1 hlog1c_nonneg]
  calc Real.log (1 + x) ≤ Real.log (1 + c) + Real.log (2 + R) := by rw [← hstep3]; exact hstep2
    _ ≤ (Real.log (1 + c) / Real.log 2) * Real.log (2 + R) + Real.log (2 + R) := by linarith
    _ = (1 + Real.log (1 + c) / Real.log 2) * Real.log (2 + R) := by ring

/-- **The per-tail numeric bound.** `(2/D)·(log(1+D/minval)+1) ≤ Kt·log(2+R)/R`, given
`D ≤ 1+c₂R`, `1/D ≤ 2/R`, and `minval ≥ m₀`: the `log`-growth bound `log_one_add_le_of_le`
absorbs `D/minval`, and `1 ≤ log(2+R)/log 4` (from `R ≥ 2`) absorbs the `+1`. -/
private lemma windowPole_tail_numeric_bound (R c₂ a₀ D m₀ minval : ℝ) (hR2 : 2 ≤ R)
    (hc₂pos : 0 < c₂) (hDR_hi : D ≤ 1 + c₂ * R) (hD_le_R : 1 / D ≤ 2 / R) (hDpos : 0 < D)
    (hm₀pos : 0 < m₀) (hminval_pos : 0 < minval) (hmin_ge : m₀ ≤ minval) :
    let Ktc := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2
    let Kt := 4 * (Ktc + 1 / Real.log 4)
    (2 / D) * (Real.log (1 + D / minval) + 1) ≤ Kt * Real.log (2 + R) / R := by
  intro Ktc Kt
  have hRpos : (0 : ℝ) < R := by linarith
  have hRnn : (0 : ℝ) ≤ R := hRpos.le
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2Rge : Real.log 4 ≤ Real.log (2 + R) := Real.log_le_log (by norm_num) (by linarith)
  have hone_le : (1 : ℝ) ≤ Real.log (2 + R) / Real.log 4 := by
    rw [le_div_iff₀ hlog4pos, one_mul]; exact hlog2Rge
  have hDminval_le : D / minval ≤ ((1 + c₂) / m₀) * (2 + R) := by
    have h1 : D / minval ≤ D / m₀ := div_le_div_of_nonneg_left hDpos.le hm₀pos hmin_ge
    have h2 : D / m₀ ≤ (1 + c₂ * R) / m₀ := div_le_div_of_nonneg_right hDR_hi hm₀pos.le
    have h3 : (1 + c₂ * R) / m₀ ≤ ((1 + c₂) / m₀) * (2 + R) := by
      rw [div_le_iff₀ hm₀pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm₀pos]
      nlinarith
    linarith
  have hlogD : Real.log (1 + D / minval) ≤ Ktc * Real.log (2 + R) :=
    log_one_add_le_of_le (D / minval) R ((1 + c₂) / m₀) (by positivity) hRnn (by positivity)
      hDminval_le
  have h2D_le : 2 / D ≤ 4 / R := by
    have : 2 * (1 / D) ≤ 2 * (2 / R) := mul_le_mul_of_nonneg_left hD_le_R (by norm_num)
    calc (2 : ℝ) / D = 2 * (1 / D) := by ring
      _ ≤ 2 * (2 / R) := this
      _ = 4 / R := by ring
  have hnn : (0 : ℝ) ≤ Real.log (1 + D / minval) + 1 := by
    have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + D / minval)
    linarith
  have hstep1 : (2 / D) * (Real.log (1 + D / minval) + 1) ≤ (4 / R) * (Real.log (1 + D / minval) + 1) :=
    mul_le_mul_of_nonneg_right h2D_le hnn
  have hstep2 : (4 / R) * (Real.log (1 + D / minval) + 1)
      ≤ (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hlogD, hone_le]
  have hfin : (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4)
      = Kt * Real.log (2 + R) / R := by
    show (4 / R) * (Ktc * Real.log (2 + R) + Real.log (2 + R) / Real.log 4)
      = 4 * (Ktc + 1 / Real.log 4) * Real.log (2 + R) / R
    field_simp
  linarith [hstep1, hstep2, hfin.le, hfin.ge]

/-- **The middle-piece numeric bound.** `(1/D)·(log(1+|γ|)+log(1+|γ|/a)) ≤ (2/R)(Km1c+Km2c)
·log(2+R)`, given `D=1+a+|γ|`, `a+|γ| ≤ c₂R`, `1/D ≤ 2/R`, and `a > a₀`: both log arguments
are bounded linearly in `R` (`|γ| ≤ c₂(2+R)`, `|γ|/a ≤ (c₂/a₀)(2+R)`) via `a₀ < a`. -/
private lemma windowPole_mid_numeric_bound (a γ R c₂ a₀ D : ℝ) (ha₀pos : 0 < a₀) (ha : a₀ < a)
    (hc₂pos : 0 < c₂) (hFactB : a + |γ| ≤ c₂ * R) (hDdef : D = 1 + a + |γ|)
    (hD_le_R : 1 / D ≤ 2 / R) (hRnn : 0 ≤ R) :
    let Km1c := 1 + Real.log (1 + c₂) / Real.log 2
    let Km2c := 1 + Real.log (1 + c₂ / a₀) / Real.log 2
    (1 / D) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) ≤ (2 / R) * (Km1c + Km2c) * Real.log (2 + R) := by
  intro Km1c Km2c
  have hapos : (0 : ℝ) < a := by linarith
  have hγabs_le : |γ| ≤ c₂ * (2 + R) := by nlinarith [hFactB, abs_nonneg γ]
  have hγdiva_le : |γ| / a ≤ (c₂ / a₀) * (2 + R) := by
    have h1 : |γ| / a ≤ (a + |γ|) / a₀ := by
      rw [div_le_div_iff₀ hapos ha₀pos]
      nlinarith [ha.le, abs_nonneg γ]
    have h2 : (a + |γ|) / a₀ ≤ (c₂ * R) / a₀ := div_le_div_of_nonneg_right hFactB ha₀pos.le
    have h3 : (c₂ * R) / a₀ ≤ (c₂ / a₀) * (2 + R) := by
      have heq : (c₂ * R) / a₀ = (c₂ / a₀) * R := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlog1 : Real.log (1 + |γ|) ≤ Km1c * Real.log (2 + R) :=
    log_one_add_le_of_le |γ| R c₂ (abs_nonneg γ) hRnn hc₂pos.le hγabs_le
  have hlog2 : Real.log (1 + |γ| / a) ≤ Km2c * Real.log (2 + R) :=
    log_one_add_le_of_le (|γ| / a) R (c₂ / a₀) (by positivity) hRnn (by positivity) hγdiva_le
  have hh1 : (0 : ℝ) ≤ Real.log (1 + |γ|) := Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg γ))
  have hh2 : (0 : ℝ) ≤ Real.log (1 + |γ| / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hstep1 : (1 / D) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
      ≤ (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a)) :=
    mul_le_mul_of_nonneg_right hD_le_R (by linarith)
  have hstep2 : (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
      ≤ (2 / R) * (Km1c + Km2c) * Real.log (2 + R) := by
    have : (2 / R) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        ≤ (2 / R) * ((Km1c + Km2c) * Real.log (2 + R)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [this]
  linarith [hstep1, hstep2]

/-- **The window-pole envelope, fully quantified.** Converts `windowPole_G_integral_bound`'s
`(a,γ)`-shaped estimate into `K'·log(2+R)/R` via the geometric facts `windowPole_norm_le_
two_mul_sep` / `windowPole_sep_le_const_mul_norm` (giving `R/2 ≤ D ≤ 1+c₂R`) and the two
numeric lemmas above, applied once to the middle piece and twice (same `D`) to the tails. -/
private lemma windowPole_G_numeric_bound (a γ R c₂ a₀ : ℝ) (ha₀pos : 0 < a₀) (ha : a₀ < a)
    (hR2 : 2 ≤ R) (hc₂pos : 0 < c₂) (hFactA : R ≤ 2 * (a + |γ|)) (hFactB : a + |γ| ≤ c₂ * R) :
    let hi := max 0 γ
    let lo := min 0 γ
    let m₀ := min 1 a₀
    let Ktc := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2
    let Kt := 4 * (Ktc + 1 / Real.log 4)
    let Km1c := 1 + Real.log (1 + c₂) / Real.log 2
    let Km2c := 1 + Real.log (1 + c₂ / a₀) / Real.log 2
    let Km := 2 * (Km1c + Km2c)
    (1 / (1 + a + |γ|)) * (Real.log (1 + |γ|) + Real.log (1 + |γ| / a))
        + (2 / ((1 + hi) + (a + hi - γ))) * (Real.log (1 + ((1 + hi) + (a + hi - γ)) / (min (1 + hi) (a + hi - γ))) + 1)
        + (2 / ((1 - lo) + (a + γ - lo))) * (Real.log (1 + ((1 - lo) + (a + γ - lo)) / (min (1 - lo) (a + γ - lo))) + 1)
      ≤ (Km + 2 * Kt) * Real.log (2 + R) / R := by
  intro hi lo m₀ Ktc Kt Km1c Km2c Km
  have hapos : (0 : ℝ) < a := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hRnn : (0 : ℝ) ≤ R := hRpos.le
  have hm₀pos : (0 : ℝ) < m₀ := lt_min one_pos ha₀pos
  have hDdef1 : (1 + hi) + (a + hi - γ) = 1 + a + |γ| := by
    show (1 + max 0 γ) + (a + max 0 γ - γ) = 1 + a + |γ|
    rcases le_total 0 γ with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  have hDdef2 : (1 - lo) + (a + γ - lo) = 1 + a + |γ| := by
    show (1 - min 0 γ) + (a + γ - min 0 γ) = 1 + a + |γ|
    rcases le_total 0 γ with h | h
    · rw [min_eq_left h, abs_of_nonneg h]; ring
    · rw [min_eq_right h, abs_of_nonpos h]; ring
  set D : ℝ := 1 + a + |γ| with hDdef
  have hDR_lo : R / 2 ≤ D := by rw [hDdef]; have := abs_nonneg γ; linarith
  have hDR_hi : D ≤ 1 + c₂ * R := by rw [hDdef]; linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hD_le_R : 1 / D ≤ 2 / R := by rw [div_le_div_iff₀ hDpos hRpos]; linarith
  have hminp1 : min (1 : ℝ) a ≤ 1 + hi := by
    have hhi0 : (0 : ℝ) ≤ hi := le_max_left 0 γ
    calc min (1 : ℝ) a ≤ 1 := min_le_left _ _
      _ ≤ 1 + hi := by linarith
  have hminq1 : min (1 : ℝ) a ≤ a + hi - γ := by
    have hhiγ : γ ≤ hi := le_max_right 0 γ
    calc min (1 : ℝ) a ≤ a := min_le_right _ _
      _ ≤ a + hi - γ := by linarith
  have hminp2 : min (1 : ℝ) a ≤ 1 - lo := by
    have hlo0 : lo ≤ (0 : ℝ) := min_le_left 0 γ
    calc min (1 : ℝ) a ≤ 1 := min_le_left _ _
      _ ≤ 1 - lo := by linarith
  have hminq2 : min (1 : ℝ) a ≤ a + γ - lo := by
    have hloγ : lo ≤ γ := min_le_right 0 γ
    calc min (1 : ℝ) a ≤ a := min_le_right _ _
      _ ≤ a + γ - lo := by linarith
  have hm0_le : m₀ ≤ min (1 : ℝ) a := min_le_min (le_refl 1) ha.le
  have hmin_ge1 : m₀ ≤ min (1 + hi) (a + hi - γ) := hm0_le.trans (le_min hminp1 hminq1)
  have hmin_ge2 : m₀ ≤ min (1 - lo) (a + γ - lo) := hm0_le.trans (le_min hminp2 hminq2)
  have hminval1_pos : (0 : ℝ) < min (1 + hi) (a + hi - γ) := lt_of_lt_of_le hm₀pos hmin_ge1
  have hminval2_pos : (0 : ℝ) < min (1 - lo) (a + γ - lo) := lt_of_lt_of_le hm₀pos hmin_ge2
  have hmid := windowPole_mid_numeric_bound a γ R c₂ a₀ D ha₀pos ha hc₂pos hFactB hDdef hD_le_R hRnn
  have htail1 := windowPole_tail_numeric_bound R c₂ a₀ D m₀ (min (1 + hi) (a + hi - γ)) hR2 hc₂pos
    hDR_hi hD_le_R hDpos hm₀pos hminval1_pos hmin_ge1
  have htail2 := windowPole_tail_numeric_bound R c₂ a₀ D m₀ (min (1 - lo) (a + γ - lo)) hR2 hc₂pos
    hDR_hi hD_le_R hDpos hm₀pos hminval2_pos hmin_ge2
  rw [hDdef1, hDdef2]
  have heq : (Km + 2 * Kt) * Real.log (2 + R) / R
      = (2 / R) * (Km1c + Km2c) * Real.log (2 + R) + Kt * Real.log (2 + R) / R + Kt * Real.log (2 + R) / R := by
    show (2 * (Km1c + Km2c) + 2 * Kt) * Real.log (2 + R) / R
      = (2 / R) * (Km1c + Km2c) * Real.log (2 + R) + Kt * Real.log (2 + R) / R + Kt * Real.log (2 + R) / R
    field_simp
    ring
  rw [heq]
  linarith [hmid, htail1, htail2]

/-- **The isolated real-analytic residue of stage 3b** (elementary-envelope form).
For `σ > 1` and `C ≥ 0`, the envelope `windowPoleMajorant C σ ρ` is integrable in
`τ` and its integral is `≤ K·log(2+‖ρ‖)/‖ρ‖²`, uniformly over `ρ` with `Re ρ < 1`,
`‖ρ‖ ≥ 2`.

Honest decomposition (constants explicit). Write `a := σ − ρ.re > σ − 1 > 0`,
`γ := ρ.im`, `R := ‖ρ‖ ≥ 2`. The whole envelope collapses to a *single*
convolution: since `σ ≥ 1` the elementary inequality
`(σ+|τ|)/(1+τ²) ≤ 2σ/(1+|τ|)` holds (its quadratic in `|τ|` has discriminant
`−(7σ+1)(σ−1) ≤ 0`), so
`∫ windowPoleMajorant ≤ (√2·C/R)·2σ·H` with the one convolution
`H := ∫ 1/((1+|τ|)(a+|τ−γ|)) dτ`. It therefore suffices to prove
`H ≤ c(σ)·log(2+R)/R`. The two supporting facts are both elementary and verified:
`R/2 ≤ (σ−ρ.re) + |ρ.im| = a + |γ|` (from `‖ρ‖ ≤ |ρ.re|+|ρ.im|`, splitting on the
sign of `ρ.re`), and the collapse inequality above.

`H` is bounded by a `|γ| ≤ R/2` (β-dominant, `a ≥ R/2`, `H ≤ ∫ 1/((1+|τ|)a) …`)
versus `|γ| > R/2` (γ-dominant) case-split, the `log` produced by
`∫ 1/(a+u) du = log` on the pole window `|τ−γ| ≤ |γ|/2` and by
`∫ 1/(1+u) du = log` on the origin window; the far tails give a convergent
`1/((1+|τ|)|τ−γ|) ~ 1/τ²` remainder. The hand-built antiderivative
`∫ x/(1+x²) = ½·log(1+x²)` (`hasDerivAt (fun x => ½ log(1+x²)) (x/(1+x²))` + FTC,
absent from Mathlib) is available if one keeps the `H₂ + H₃` two-integral form
instead of the single-`H` collapse.

Integrability of the envelope follows from the same `1/τ²` tail majorant. This is
the single named residue of stage 3b; everything upstream and downstream is
`sorry`-free. -/
lemma windowPoleMajorant_integral_bound (C σ : ℝ) (hC : 0 ≤ C) (hσ : 1 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      Integrable (windowPoleMajorant C σ ρ) ∧
      (∫ τ : ℝ, windowPoleMajorant C σ ρ τ) ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2 := by
  set a₀ : ℝ := σ - 1 with ha₀def
  have ha₀pos : 0 < a₀ := by rw [ha₀def]; linarith
  set c₂ : ℝ := σ / 2 + Real.sqrt 2 with hc₂def
  have hc₂pos : 0 < c₂ := by rw [hc₂def]; positivity
  set m₀ : ℝ := min 1 a₀ with hm₀def
  set Ktc : ℝ := 1 + Real.log (1 + (1 + c₂) / m₀) / Real.log 2 with hKtcdef
  set Kt : ℝ := 4 * (Ktc + 1 / Real.log 4) with hKtdef
  set Km1c : ℝ := 1 + Real.log (1 + c₂) / Real.log 2 with hKm1cdef
  set Km2c : ℝ := 1 + Real.log (1 + c₂ / a₀) / Real.log 2 with hKm2cdef
  set Km : ℝ := 2 * (Km1c + Km2c) with hKmdef
  set K : ℝ := 2 * Real.sqrt 2 * C * σ * (Km + 2 * Kt) with hKdef
  have hKnn : 0 ≤ K := by
    have h1 : (0 : ℝ) ≤ Ktc := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + (1 + c₂) / m₀)
      have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      rw [hKtcdef]; positivity
    have h2 : (0 : ℝ) ≤ Km1c := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + c₂)
      rw [hKm1cdef]; positivity
    have h3 : (0 : ℝ) ≤ Km2c := by
      have := Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + c₂ / a₀)
      rw [hKm2cdef]; positivity
    have h4 : (0 : ℝ) ≤ Kt := by rw [hKtdef]; positivity
    have h5 : (0 : ℝ) ≤ Km := by rw [hKmdef]; linarith
    rw [hKdef]; positivity
  refine ⟨K, hKnn, fun ρ hρre hρnorm => ?_⟩
  set a : ℝ := σ - ρ.re with hadef
  set γ : ℝ := ρ.im with hγdef
  set R : ℝ := ‖ρ‖ with hRdef
  have hapos : 0 < a := by rw [hadef]; linarith
  have hRpos : 0 < R := by rw [hRdef]; linarith [hρnorm]
  have hFactA : R ≤ 2 * (a + |γ|) := windowPole_norm_le_two_mul_sep hσ hρre hρnorm
  have hFactB : a + |γ| ≤ c₂ * R := windowPole_sep_le_const_mul_norm hσ hρnorm
  obtain ⟨hGI, hGB⟩ := windowPole_G_integral_bound a γ hapos
  have hGnum := windowPole_G_numeric_bound a γ R c₂ a₀ ha₀pos (by rw [hadef]; linarith [hρre])
    hρnorm hc₂pos hFactA hFactB
  have hGtot : (∫ τ : ℝ, (1 : ℝ) / ((1 + |τ|) * (a + |τ - γ|))) ≤ (Km + 2 * Kt) * Real.log (2 + R) / R :=
    hGB.trans hGnum
  have hdom : ∀ τ : ℝ, windowPoleMajorant C σ ρ τ
      ≤ (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|))) := by
    intro τ
    have hcollapse := windowPole_collapse_ineq hσ.le τ
    have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have h1t : (0 : ℝ) < 1 + |τ| := by positivity
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    have hkey : (σ + |τ|) * (1 + |τ|) ≤ (2 * σ) * (1 + τ ^ 2) := by
      rw [div_le_div_iff₀ ht2 h1t] at hcollapse; linarith
    have hsqrt2nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    show Real.sqrt 2 * C * (σ + |τ|) / ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)
      ≤ (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|)))
    rw [← hadef, ← hγdef, ← hRdef, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg hsqrt2nn hC) hDpos.le),
      mul_pos hDpos hRpos]
  have hnn : ∀ τ : ℝ, 0 ≤ windowPoleMajorant C σ ρ τ := by
    intro τ
    show (0 : ℝ) ≤ Real.sqrt 2 * C * (σ + |τ|) / ((1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖)
    rw [← hadef, ← hγdef, ← hRdef]
    have hDpos : (0 : ℝ) < a + |τ - γ| := by have := abs_nonneg (τ - γ); linarith
    positivity
  have hmajI : Integrable (fun τ => (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|)))) :=
    hGI.const_mul _
  have hmeas : AEStronglyMeasurable (windowPoleMajorant C σ ρ) MeasureTheory.volume := by
    apply Continuous.aestronglyMeasurable
    unfold windowPoleMajorant
    have hden_cont : Continuous (fun τ : ℝ => (1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖) := by
      fun_prop
    have hden_ne : ∀ τ, (1 + τ ^ 2) * ((σ - ρ.re) + |τ - ρ.im|) * ‖ρ‖ ≠ 0 := by
      intro τ
      have hDpos : (0 : ℝ) < (σ - ρ.re) + |τ - ρ.im| := by
        rw [show (σ - ρ.re) = a from hadef.symm, show ρ.im = γ from hγdef.symm]
        have := abs_nonneg (τ - γ); linarith
      have hRnn : (0 : ℝ) < ‖ρ‖ := by rw [← hRdef]; exact hRpos
      positivity
    exact (continuous_const.mul (by fun_prop)).div hden_cont hden_ne
  refine ⟨MeasureTheory.Integrable.mono' hmajI hmeas (Filter.Eventually.of_forall (fun τ => by
    rw [Real.norm_of_nonneg (hnn τ)]; exact hdom τ)), ?_⟩
  calc (∫ τ : ℝ, windowPoleMajorant C σ ρ τ)
      ≤ ∫ τ : ℝ, (2 * Real.sqrt 2 * C * σ / R) * (1 / ((1 + |τ|) * (a + |τ - γ|))) :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hmajI
          (Filter.Eventually.of_forall hdom)
    _ = (2 * Real.sqrt 2 * C * σ / R) * ∫ τ : ℝ, (1 / ((1 + |τ|) * (a + |τ - γ|))) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (2 * Real.sqrt 2 * C * σ / R) * ((Km + 2 * Kt) * Real.log (2 + R) / R) := by
        apply mul_le_mul_of_nonneg_left hGtot (by positivity)
    _ = K * Real.log (2 + R) / R ^ 2 := by
        rw [hKdef]; field_simp

/-- **The two-parameter window–pole integral estimate (the isolated residue).**
On a vertical line `Re = σ` with `σ > 1`, the window envelope `‖M_g(σ+iτ)‖`
(`C/(1+τ²)` decay) integrated against the moved pole `‖s‖/(‖s−ρ‖·‖ρ‖)` is bounded
by `K·log(2+‖ρ‖)/‖ρ‖²`, uniformly over zeros `ρ` (`Re ρ < 1`, `‖ρ‖ ≥ 2`).

Mechanism (the honest gap): the cancellation `1/(s−ρ)+1/ρ = s/((s−ρ)ρ)` has
already been applied, so the integrand is `‖M_g‖·‖s‖/(‖s−ρ‖‖ρ‖)`. Split at
`|τ − Im ρ| ≤ 1`: on the *near* piece `‖s−ρ‖ ≥ σ−1` (uniform, from `Re ρ < 1 < σ`)
and the window's `C/(1+τ²)` decay controls the mass; on the *far* piece
`‖s−ρ‖ ≥ |τ − Im ρ|` and the `1/((1+|τ|)|τ−γ|)` convolution produces the `log`.
Mathlib lacks `∫ 1/√(a²+x²)`, so the sharp bound must be built by hand; this is
the single named residue of stage 3b. -/
lemma window_pole_integral_bound
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      (∫ τ : ℝ, ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ‖ * ‖ρ‖))
        ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2 := by
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  have hC0 : 0 ≤ C := by
    have := le_trans (norm_nonneg _) (hC 0); simpa using this
  obtain ⟨K, hK0, hcore⟩ := windowPoleMajorant_integral_bound C σ hC0 hσ
  refine ⟨K, hK0, fun ρ hρre hρnorm => ?_⟩
  obtain ⟨hInt, hBound⟩ := hcore ρ hρre hρnorm
  have hσnn : (0 : ℝ) ≤ σ := by linarith
  have hσρ : ρ.re < σ := lt_trans hρre hσ
  have hRpos : 0 < ‖ρ‖ := lt_of_lt_of_le (by norm_num) hρnorm
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun τ => ?_) hInt
    (ae_of_all _ fun τ => ?_)) hBound
  · positivity
  · have ht2 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have hDp : (0 : ℝ) < (σ - ρ.re) + |τ - ρ.im| :=
      add_pos_of_pos_of_nonneg (by linarith) (abs_nonneg _)
    have hSbound : ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ≤ σ + |τ| := by
      rw [Complex.norm_add_mul_I,
        show σ + |τ| = Real.sqrt ((σ + |τ|) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt; nlinarith [abs_nonneg τ, sq_abs τ, hσnn]
    have hDbound : ((σ - ρ.re) + |τ - ρ.im|) / Real.sqrt 2
        ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - ρ‖ := by
      set z : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I - ρ with hz
      have hre : z.re = σ - ρ.re := by
        rw [hz]; simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      have him : z.im = τ - ρ.im := by
        rw [hz]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
      have hkey : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
        have hL : (0 : ℝ) ≤ |z.re| + |z.im| := by positivity
        have hRnn : (0 : ℝ) ≤ Real.sqrt 2 * ‖z‖ := by positivity
        have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
            Complex.normSq_apply]
          nlinarith [sq_abs z.re, sq_abs z.im, add_sq_le (a := |z.re|) (b := |z.im|)]
        calc |z.re| + |z.im| = Real.sqrt ((|z.re| + |z.im|) ^ 2) := (Real.sqrt_sq hL).symm
          _ ≤ Real.sqrt ((Real.sqrt 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 2 * ‖z‖ := Real.sqrt_sq hRnn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)]
      calc (σ - ρ.re) + |τ - ρ.im| ≤ |z.re| + |z.im| := by
            rw [hre, him]; gcongr; exact le_abs_self _
        _ ≤ Real.sqrt 2 * ‖z‖ := hkey
        _ = ‖z‖ * Real.sqrt 2 := by ring
    have hgeom := windowPole_pointwise (hC τ) (norm_nonneg _) hSbound
      hDbound hDp hRpos ht2 hC0 (add_nonneg hσnn (abs_nonneg τ))
    simpa only [windowPoleMajorant] using hgeom

/-- **The per-zero `L¹`-in-`τ` bound.** From the two-parameter residue, each
zero's integrated mass is controlled by `K·m_ρ·log(2+‖ρ‖)/‖ρ‖²` — reduce
`‖zeroTerm‖` to `m_ρ·(‖M_g‖·‖s‖/(‖s−ρ‖‖ρ‖))` via the cancellation, pull the
real constant `m_ρ` out of the integral, and apply the residue. -/
lemma zeroTerm_integral_norm_le
    (g : ℝ → ℝ) (σ : ℝ) (hσ : 1 < σ) {K : ℝ}
    (hKbd : ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      (∫ τ : ℝ, ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ‖ * ‖ρ‖))
        ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2)
    (u : XiZeros) (hu : 2 ≤ ‖u.val‖) :
    (∫ τ : ℝ, ‖zeroTerm g σ u τ‖)
      ≤ K * ((xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by
  have hre : (u.val).re < 1 := ((xi_zero_iff u.val).mp u.property).2.2
  have hu_ne : (u.val : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  -- pointwise: ‖zeroTerm‖ = m_ρ · (‖M_g‖·‖s‖ / (‖s−ρ‖·‖ρ‖))
  have hpt : ∀ τ : ℝ, ‖zeroTerm g σ u τ‖
      = (xiDivisor u.val : ℝ) *
        (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) := by
    intro τ
    have hs_ne : (σ : ℂ) + (τ : ℂ) * Complex.I - u.val ≠ 0 := by
      intro h
      have hre2 := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.zero_re] at hre2
      linarith [hre, hσ]
    have hcancel : (1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val
        = ((σ : ℂ) + (τ : ℂ) * Complex.I) /
            (((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) * u.val) := by
      field_simp
      ring
    have hnorm_m : ‖(xiDivisor u.val : ℂ)‖ = (xiDivisor u.val : ℝ) := by
      rw [Complex.norm_intCast]; exact abs_of_nonneg (xiDivisor_nonneg u.val)
    simp only [zeroTerm]
    rw [hcancel, norm_mul, norm_mul, hnorm_m, norm_div, norm_mul]
    ring
  calc (∫ τ : ℝ, ‖zeroTerm g σ u τ‖)
      = ∫ τ : ℝ, (xiDivisor u.val : ℝ) *
          (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
            (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) := by
        congr 1; funext τ; exact hpt τ
    _ = (xiDivisor u.val : ℝ) * ∫ τ : ℝ,
          (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
            (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (xiDivisor u.val : ℝ) * (K * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hKbd u.val hre hu) (xiDivisor_nonneg u.val)
    _ = K * ((xiDivisor u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by ring

/-- **W3 stage 3b, summability input.** The absolute `L¹`-in-`τ` masses of the
zero terms are summable over the zeros: reduce to the two-parameter window–pole
estimate (`window_pole_integral_bound`) per zero and compare against the
log-weighted square-summable series (`xiZeros_summable_divisor_log_inv_sq`),
discarding the finitely many zeros with `‖ρ‖ < 2`. -/
lemma zeroTerm_summable_integral_norm
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun u : XiZeros => ∫ τ : ℝ, ‖zeroTerm g σ u τ‖) := by
  obtain ⟨K, hK0, hKbd⟩ := window_pole_integral_bound x hx g hg σ hσ
  -- zeros with `‖ρ‖ < 2` are finitely many; drop them
  have hs_fin : {u : XiZeros | ‖u.val‖ < 2}.Finite :=
    (xiZeros_finite_norm_le 2).subset (fun u hu => by
      simp only [Set.mem_setOf_eq] at hu ⊢; linarith)
  rw [← Set.Finite.summable_compl_iff hs_fin]
  have hmaj := (Set.Finite.summable_compl_iff hs_fin).mpr
      (xiZeros_summable_divisor_log_inv_sq.mul_left K)
  refine Summable.of_nonneg_of_le
    (fun v => integral_nonneg (fun τ => norm_nonneg _)) (fun v => ?_) hmaj
  have hv2 : 2 ≤ ‖(v.val).val‖ := not_lt.mp v.property
  exact zeroTerm_integral_norm_le g σ hσ hKbd v.val hv2

/-- **W3 stage 3b — the zero-side swap.** On a vertical line `Re = σ` avoiding
every zero of `ξ`, the `τ`-integral of the window transform against the zero
series of `ξ′/ξ` swaps with the sum over zeros. -/
theorem mellinWindow_zero_tsum_swap
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val)))
      = ∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val) := by
  -- every zero has `re < 1 < σ`, so the line `Re = σ` avoids all of them
  have hσ_ne : ∀ u : XiZeros, (u.val).re ≠ σ := fun u =>
    ne_of_lt (lt_trans ((xi_zero_iff u.val).mp u.property).2.2 hσ)
  have hint := integral_tsum_of_summable_integral_norm
    (F := zeroTerm g σ)
    (fun u => zeroTerm_integrable x hx g hg σ hσ_ne u)
    (zeroTerm_summable_integral_norm x hx g hg σ hσ)
  have hLHS : (∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val)))
      = ∫ τ : ℝ, ∑' u : XiZeros, zeroTerm g σ u τ := by
    congr 1
    funext τ
    simp only [zeroTerm]
    rw [← tsum_mul_left]
  have hRHS : (∑' u : XiZeros, (xiDivisor u.val : ℂ) *
          ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val))
      = ∑' u : XiZeros, ∫ τ : ℝ, zeroTerm g σ u τ := by
    apply tsum_congr
    intro u
    rw [← integral_const_mul]
    congr 1
    funext τ
    simp only [zeroTerm]
    ring
  rw [hLHS, hRHS]
  exact hint.symm

end RiemannHypothesis.Xi
