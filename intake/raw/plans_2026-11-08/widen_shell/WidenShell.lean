import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Thesis_CC_integrable_mul_cont
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel
import Theorems.Thm_RH_Bet_archKernel_ge_log
import Theorems.Thm_RH_Bet_archKernel_ge_zero_val
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq

/-!
# widen_shell: the shell each level step adds is positive, and `widen_core` is one cross-term inequality

Tom: "what can we do with that yeah widen core", "Yes, build both".

`RH.Stitch.TransferStep.widen_core` asks: `W_n ≥ 0` on photon-free windows of level `n` gives `W_n ≥ 0` on photon-free
windows of level `n + 1`. The new support is the shell `log(n − ½)/2 ≤ |w| ≤ log(n + 1)/2`, of log-width
`ω_n = shellWidth n ≈ 3/(4n)`.

* **The shell is positive.** A window `e` living in the shell has autocorrelation zero on `(R − r, 2r)`, so the prime comb
  meets only `m = n` (`primeComb_shell`); its support has measure `2ω_n`, so its energy below a cutoff `T` is at most
  `2ω_n T ∫ e²` (`sq_integral_abs_le_shell`, `low_le`), and above `T` the archimedean kernel is at least
  `−5.39 + ½ log(T/2)` (`arch_lower`). Hence `W_n(e) ≥ c_n ∫ e²` (`weilForm_shell`, `weilForm_shell_margin`), with
  `c_n = shellMargin n = ½(ℓ_n − log ℓ_n) − 5.39 − 1/π − 2Λ(n)/√n`, `ℓ_n = log(1/(2ω_n))`, positive for `n ≥ 10¹⁰`
  (`shellMargin_pos`, `shell_pos`).
* **The split.** Every photon-free level-`(n+1)` window is a photon-free level-`n` window plus a shell window
  (`shell_split`: a smooth cutoff, and a photon-carrying bump in the overlap to move the pole moment).
* **The reduction.** With `W(a + te) = W(a) + 2t B(a, e) + t² W(e)` (`weilForm_add`, copied from
  `null_window/NullWindow.lean` at `b0099cea`), positivity at level `n + 1` is exactly
  `B_n(a, e)² ≤ W_n(a) W_n(e)` for photon-free level-`n` windows `a` and shell windows `e` (`posAt_succ_iff_crossBound`,
  `n ≥ 10¹⁰`, given `PFLevel n`); `widen_core_of_crossBound` is `widen_core`'s shape with that inequality as its input.

The equivalence means `CrossBound n` is as strong as the step; the self-terms are removed and the coupling of the new shell
to the old interior is what is left.
-/

set_option autoImplicit false

open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction

namespace RH.Connections.WidenShell

/-! ## Windows: integrability -/

lemma integrable_sq_window {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : Integrable (fun w => g w ^ 2) :=
  (hg.smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -(Real.log y / 2)) (b := Real.log y / 2)) fun w hw => by
      simp [hg.support w (lt_of_not_ge fun h => hw (abs_le.mp h))])

lemma integrable_abs_window {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : Integrable (fun w => |g w|) :=
  hg.smooth.continuous.abs.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -(Real.log y / 2)) (b := Real.log y / 2)) fun w hw => by
      simp [hg.support w (lt_of_not_ge fun h => hw (abs_le.mp h))])

/-! ## The prime side of a shell window -/

/-- `|A_g(u)| ≤ ∫ g²`. -/
lemma autocorr_abs_le {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (u : ℝ) :
    |autocorr g u| ≤ ∫ w, g w ^ 2 := by
  have h2 := integrable_sq_window hg
  have h2u : Integrable (fun w => g (w + u) ^ 2) := h2.comp_add_right u
  have hm : Integrable (fun w => g w * g (w + u)) :=
    RH.Thesis.CC.integrable_mul_cont hg (hg.smooth.continuous.comp (continuous_id.add continuous_const))
  unfold autocorr
  calc |∫ w, g w * g (w + u)| ≤ ∫ w, |g w * g (w + u)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, (g w ^ 2 + g (w + u) ^ 2) / 2 := by
        refine integral_mono hm.abs ((h2.add h2u).div_const 2) fun w => ?_
        show |g w * g (w + u)| ≤ (g w ^ 2 + g (w + u) ^ 2) / 2
        rw [abs_mul]
        nlinarith [sq_nonneg (|g w| - |g (w + u)|), sq_abs (g w), sq_abs (g (w + u))]
    _ = ∫ w, g w ^ 2 := by
        rw [integral_div, integral_add h2 h2u, integral_add_right_eq_self (fun w => g w ^ 2) u]; ring

/-- A function vanishing off the shell `r ≤ |w| ≤ R` has autocorrelation `0` at every `u ∈ (R − r, 2r)`. -/
lemma autocorr_shell_eq_zero {r R : ℝ} {g : ℝ → ℝ} (hin : ∀ w, |w| < r → g w = 0)
    (hout : ∀ w, R < |w| → g w = 0) {u : ℝ} (h1 : R - r < u) (h2 : u < 2 * r) : autocorr g u = 0 := by
  have hz : ∀ w, g w * g (w + u) = 0 := by
    intro w
    by_cases hw : g w = 0
    · rw [hw, zero_mul]
    by_cases hwu : g (w + u) = 0
    · rw [hwu, mul_zero]
    exfalso
    have a1 : r ≤ |w| := le_of_not_gt fun h => hw (hin w h)
    have a2 : |w| ≤ R := le_of_not_gt fun h => hw (hout w h)
    have a3 : r ≤ |w + u| := le_of_not_gt fun h => hwu (hin _ h)
    have a4 : |w + u| ≤ R := le_of_not_gt fun h => hwu (hout _ h)
    rcases abs_cases w with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases abs_cases (w + u) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
      linarith
  unfold autocorr
  simp [hz]

/-- **The prime side of a shell window is one term.** If `g` vanishes off `r ≤ |w| ≤ R` with `R − r < log 2` and
`log(n − 1) < 2r`, then `|Σ_{m ≤ n} Λ(m) m^{-1/2} A_g(log m)| ≤ Λ(n) n^{-1/2} ∫ g²`. -/
lemma primeComb_shell {n : ℕ} (hn : 2 ≤ n) {y r R : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g)
    (hin : ∀ w, |w| < r → g w = 0) (hout : ∀ w, R < |w| → g w = 0)
    (hw : R - r < Real.log 2) (hlow : Real.log ((n : ℝ) - 1) < 2 * r) :
    |primeComb (n : ℝ) g| ≤ Λ n / Real.sqrt (n : ℝ) * ∫ w, g w ^ 2 := by
  have hc : 0 ≤ Λ n / Real.sqrt (n : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  unfold primeComb
  rw [Nat.floor_natCast, Finset.sum_eq_single n]
  · rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (autocorr_abs_le hg _) hc
  · intro m hm hmn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      subst this; simp
    · have hmlt : m + 1 ≤ n := by omega
      have hmR : (m : ℝ) ≤ (n : ℝ) - 1 := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmlt
        push_cast at this; linarith
      have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast h
      have h1 : R - r < Real.log m := lt_of_lt_of_le hw (Real.log_le_log (by norm_num) hm2')
      have h2 : Real.log m < 2 * r := lt_of_le_of_lt (Real.log_le_log (by linarith) hmR) hlow
      rw [autocorr_shell_eq_zero hin hout h1 h2, mul_zero]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h

/-! ## The low-frequency energy of a shell window -/

/-- Cauchy–Schwarz on a set of finite measure: `(∫_S |g|)² ≤ |S| ∫_S g²`. -/
lemma sq_setIntegral_abs_le {S : Set ℝ} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) {g : ℝ → ℝ}
    (h1 : IntegrableOn (fun w => |g w|) S) (h2 : IntegrableOn (fun w => g w ^ 2) S) :
    (∫ w in S, |g w|) ^ 2 ≤ volume.real S * ∫ w in S, g w ^ 2 := by
  set I := ∫ w in S, |g w| with hI
  set J := ∫ w in S, g w ^ 2 with hJ
  set v := volume.real S with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  rcases hv0.eq_or_lt with h0 | hpos
  · have hS0 : volume S = 0 := (measureReal_eq_zero_iff hfin).mp h0.symm
    have : I = 0 := setIntegral_measure_zero _ hS0
    rw [this, ← h0]; simp
  have key : 0 ≤ ∫ w in S, (v * |g w| - I) ^ 2 := setIntegral_nonneg hS fun w _ => sq_nonneg _
  have e : ∀ w, (v * |g w| - I) ^ 2 = (v ^ 2 * g w ^ 2 - 2 * v * I * |g w|) + I ^ 2 := by
    intro w; have : |g w| ^ 2 = g w ^ 2 := sq_abs _; linear_combination v ^ 2 * this
  have i0 : IntegrableOn (fun _ : ℝ => I ^ 2) S := integrableOn_const hfin
  have i2 : IntegrableOn (fun w => v ^ 2 * g w ^ 2) S := h2.const_mul _
  have i1 : IntegrableOn (fun w => 2 * v * I * |g w|) S := h1.const_mul _
  have i12 : IntegrableOn (fun w => v ^ 2 * g w ^ 2 - 2 * v * I * |g w|) S := i2.sub i1
  have expand : ∫ w in S, (v * |g w| - I) ^ 2 = v ^ 2 * J - 2 * v * I * I + v * I ^ 2 := by
    simp_rw [e]
    rw [integral_add i12 i0, integral_sub i2 i1, integral_const_mul, integral_const_mul, setIntegral_const,
      smul_eq_mul]
  rw [expand] at key
  have h3 : 0 ≤ v * (v * J - I ^ 2) := by nlinarith
  have := (mul_nonneg_iff_of_pos_left hpos).mp h3
  linarith

/-- **Shell Cauchy–Schwarz.** A window vanishing off `r ≤ |w| ≤ R` (`0 < r ≤ R`) has
`(∫ |g|)² ≤ 2(R − r) ∫ g²`. -/
lemma sq_integral_abs_le_shell {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g)
    (hin : ∀ w, |w| < r → g w = 0) (hout : ∀ w, R < |w| → g w = 0) :
    (∫ w, |g w|) ^ 2 ≤ 2 * (R - r) * ∫ w, g w ^ 2 := by
  set S := Icc (-R) (-r) ∪ Icc r R with hSdef
  have hS : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hdisj : Disjoint (Icc (-R) (-r)) (Icc r R) :=
    Set.disjoint_left.mpr fun w h1 h2 => by linarith [h1.2, h2.1]
  have hvol : volume.real S = 2 * (R - r) := by
    rw [hSdef, measureReal_union hdisj measurableSet_Icc (h₁ := measure_Icc_lt_top.ne) (h₂ := measure_Icc_lt_top.ne), Real.volume_real_Icc_of_le (by linarith),
      Real.volume_real_Icc_of_le hrR]; ring
  have hfin : volume S ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)).ne
  have hoff : ∀ w, w ∉ S → g w = 0 := by
    intro w hw
    simp only [hSdef, Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hw
    rcases lt_or_ge |w| r with h | h
    · exact hin w h
    · apply hout
      rcases hw with ⟨h3 | h3, h4 | h4⟩ <;> rcases abs_cases w with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  have e1 : ∫ w, |g w| = ∫ w in S, |g w| :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hoff w hw, abs_zero]).symm
  have e2 : ∫ w, g w ^ 2 = ∫ w in S, g w ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hoff w hw]; ring).symm
  rw [e1, e2, ← hvol]
  exact sq_setIntegral_abs_le hS hfin (integrable_abs_window hg).integrableOn (integrable_sq_window hg).integrableOn

/-- `|ĝ(τ)| ≤ ∫ |g|`. -/
lemma abs_cosTransform_le {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w, |h w| := by
  unfold cosTransform
  calc |∫ w, h w * Real.cos (τ * w)| ≤ ∫ w, |h w * Real.cos (τ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |h w| := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _)
        (integrable_abs_window hh) (Filter.Eventually.of_forall fun w => ?_)
      show |h w * Real.cos (τ * w)| ≤ |h w|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The energy below `T` is at most `T (∫ |g|)²`. -/
lemma low_le {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) {T : ℝ} (hT : 0 < T) :
    ∫ τ in Ioc (0 : ℝ) T, cosTransform h τ ^ 2 ≤ T * (∫ w, |h w|) ^ 2 := by
  have hint : IntegrableOn (fun τ => cosTransform h τ ^ 2) (Ioc 0 T) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hh).integrableOn
  calc ∫ τ in Ioc (0 : ℝ) T, cosTransform h τ ^ 2 ≤ ∫ τ in Ioc (0 : ℝ) T, (∫ w, |h w|) ^ 2 := by
        refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc fun τ _ => ?_
        have h1 := abs_cosTransform_le hh τ
        calc cosTransform h τ ^ 2 = |cosTransform h τ| ^ 2 := (sq_abs _).symm
          _ ≤ (∫ w, |h w|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = T * (∫ w, |h w|) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]

/-! ## The archimedean side -/

/-- **The archimedean term above and below a cutoff.** For `T > 0`, with `L = ∫_0^T ĝ²`:
`∫_0^∞ ĝ² k ≥ (−5.39 + ½ log(T/2)) π ∫ g² − ½ log(T/2) L`. -/
lemma arch_lower {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) {T : ℝ} (hT : 0 < T) :
    (-5.39 + (1 / 2) * Real.log (T / 2)) * (Real.pi * ∫ w, g w ^ 2)
        - (1 / 2) * Real.log (T / 2) * ∫ τ in Ioc (0 : ℝ) T, cosTransform g τ ^ 2
      ≤ ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  have hk := RH.Bet.integrableOn_sq_arch hg
  have hc := RH.Thesis.CC.integrable_cosTransform_sq hg
  have hP := RH.Thesis.Base.plancherel_window hg
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) :=
    Set.disjoint_left.mpr fun τ h1 h2 => absurd h1.2 (not_le.mpr h2)
  have hsplitk : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = (∫ τ in Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * archKernel τ)
        + ∫ τ in Ioi T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union hdisj measurableSet_Ioi
      (hk.mono_set Ioc_subset_Ioi_self) (hk.mono_set (Ioi_subset_Ioi hT.le))]
  have hsplitc : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2
      = (∫ τ in Ioc (0 : ℝ) T, cosTransform g τ ^ 2) + ∫ τ in Ioi T, cosTransform g τ ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union hdisj measurableSet_Ioi hc.integrableOn hc.integrableOn]
  have hlow : -5.39 * ∫ τ in Ioc (0 : ℝ) T, cosTransform g τ ^ 2
      ≤ ∫ τ in Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hc.integrableOn.const_mul _) (hk.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun τ hτ => ?_
    have := RH.Bet.archKernel_ge_zero_val hτ.1.le
    nlinarith [sq_nonneg (cosTransform g τ)]
  have hhigh : (-5.39 + (1 / 2) * Real.log (T / 2)) * ∫ τ in Ioi T, cosTransform g τ ^ 2
      ≤ ∫ τ in Ioi T, cosTransform g τ ^ 2 * archKernel τ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hc.integrableOn.const_mul _) (hk.mono_set (Ioi_subset_Ioi hT.le)) measurableSet_Ioi
      fun τ hτ => ?_
    have hτ' : T < τ := hτ
    have h1 := RH.Bet.archKernel_ge_log (hT.trans hτ')
    have h2 : Real.log (T / 2) ≤ Real.log (τ / 2) := Real.log_le_log (by positivity) (by linarith)
    nlinarith [sq_nonneg (cosTransform g τ)]
  set L := ∫ τ in Ioc (0 : ℝ) T, cosTransform g τ ^ 2
  set U := ∫ τ in Ioi T, cosTransform g τ ^ 2
  set J := ∫ w, g w ^ 2
  have hU : U = Real.pi * J - L := by rw [← hP, hsplitc]; ring
  have key : (-5.39 + (1 / 2) * Real.log (T / 2)) * (Real.pi * J) - (1 / 2) * Real.log (T / 2) * L
      = -5.39 * L + (-5.39 + (1 / 2) * Real.log (T / 2)) * U := by rw [hU]; ring
  rw [hsplitk, key]
  linarith

/-! ## Shell positivity -/

/-- **The Weil form on a shell window.** Let `e` be a photon-free window vanishing off `r ≤ |w| ≤ R`, with
`0 < r ≤ R`, `R − r < log 2` and `log(n − 1) < 2r`. Then for every cutoff `T ≥ 2`,
`W_n(e) ≥ (−5.39 + ½ log(T/2) − ½ log(T/2) · T · 2(R − r)/π − 2Λ(n)/√n) ∫ e²`. -/
theorem weilForm_shell {n : ℕ} (hn : 2 ≤ n) {y r R : ℝ} {e : ℝ → ℝ} (he : IsWindow y e)
    (heM : poleMoment e = 0) (hr : 0 < r) (hrR : r ≤ R) (hin : ∀ w, |w| < r → e w = 0)
    (hout : ∀ w, R < |w| → e w = 0) (hw : R - r < Real.log 2) (hlow : Real.log ((n : ℝ) - 1) < 2 * r)
    {T : ℝ} (hT : 2 ≤ T) :
    (-5.39 + (1 / 2) * Real.log (T / 2) - (1 / 2) * Real.log (T / 2) * T * (2 * (R - r)) / Real.pi
        - 2 * (Λ n / Real.sqrt (n : ℝ))) * ∫ w, e w ^ 2 ≤ weilForm (n : ℝ) e := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log (T / 2) := Real.log_nonneg (by linarith)
  have hpi := Real.pi_pos
  have hA := arch_lower he hT0
  have hL := low_le he hT0
  have hCS := sq_integral_abs_le_shell hr hrR he hin hout
  have hPc := primeComb_shell hn he hin hout hw hlow
  set J := ∫ w, e w ^ 2 with hJdef
  set L := ∫ τ in Ioc (0 : ℝ) T, cosTransform e τ ^ 2 with hLdef
  set K := ∫ τ in Ioi (0 : ℝ), cosTransform e τ ^ 2 * archKernel τ with hKdef
  set P := primeComb (n : ℝ) e with hPdef
  set lam := Λ n / Real.sqrt (n : ℝ) with hlam
  have hJ : 0 ≤ J := integral_nonneg fun w => sq_nonneg _
  have hL2 : L ≤ T * (2 * (R - r)) * J := by
    calc L ≤ T * (∫ w, |e w|) ^ 2 := hL
      _ ≤ T * (2 * (R - r) * J) := mul_le_mul_of_nonneg_left hCS hT0.le
      _ = T * (2 * (R - r)) * J := by ring
  have hW : weilForm (n : ℝ) e = 2 * poleMoment e ^ 2 + (1 / Real.pi) * K - 2 * P := rfl
  have hP' : P ≤ lam * J := (abs_le.mp hPc).2
  have h1 : (-5.39 + (1 / 2) * Real.log (T / 2)) * J - (1 / 2) * Real.log (T / 2) / Real.pi * L
      ≤ (1 / Real.pi) * K := by
    have hpi' : Real.pi ≠ 0 := hpi.ne'
    have : (1 / Real.pi) * K - ((-5.39 + (1 / 2) * Real.log (T / 2)) * J
          - (1 / 2) * Real.log (T / 2) / Real.pi * L)
        = (1 / Real.pi) * (K - ((-5.39 + (1 / 2) * Real.log (T / 2)) * (Real.pi * J)
          - (1 / 2) * Real.log (T / 2) * L)) := by
      field_simp
    have h0 : 0 ≤ (1 / Real.pi) * (K - ((-5.39 + (1 / 2) * Real.log (T / 2)) * (Real.pi * J)
          - (1 / 2) * Real.log (T / 2) * L)) := mul_nonneg (by positivity) (sub_nonneg.mpr hA)
    linarith
  have h2 : (1 / 2) * Real.log (T / 2) / Real.pi * L
      ≤ (1 / 2) * Real.log (T / 2) / Real.pi * (T * (2 * (R - r)) * J) :=
    mul_le_mul_of_nonneg_left hL2 (by positivity)
  have h3 : (1 / 2) * Real.log (T / 2) / Real.pi * (T * (2 * (R - r)) * J)
      = (1 / 2) * Real.log (T / 2) * T * (2 * (R - r)) / Real.pi * J := by ring
  rw [hW, heM]
  have h4 : (-5.39 + (1 / 2) * Real.log (T / 2) - (1 / 2) * Real.log (T / 2) * T * (2 * (R - r)) / Real.pi
        - 2 * lam) * J
      = (-5.39 + (1 / 2) * Real.log (T / 2)) * J - (1 / 2) * Real.log (T / 2) * T * (2 * (R - r)) / Real.pi * J
        - 2 * (lam * J) := by ring
  rw [h4]
  nlinarith

/-- **Shell positivity with an explicit margin.** Under the hypotheses of `weilForm_shell`, with `ω = R − r > 0`
and `ℓ = log(1/(2ω)) ≥ 1`: `W_n(e) ≥ (½(ℓ − log ℓ) − 5.39 − 1/π − 2Λ(n)/√n) ∫ e²`. -/
theorem weilForm_shell_margin {n : ℕ} (hn : 2 ≤ n) {y r R : ℝ} {e : ℝ → ℝ} (he : IsWindow y e)
    (heM : poleMoment e = 0) (hr : 0 < r) (hrR : r < R) (hin : ∀ w, |w| < r → e w = 0)
    (hout : ∀ w, R < |w| → e w = 0) (hw : R - r < Real.log 2) (hlow : Real.log ((n : ℝ) - 1) < 2 * r)
    (hℓ : 1 ≤ Real.log (1 / (2 * (R - r)))) :
    ((1 / 2) * (Real.log (1 / (2 * (R - r))) - Real.log (Real.log (1 / (2 * (R - r))))) - 5.39 - 1 / Real.pi
        - 2 * (Λ n / Real.sqrt (n : ℝ))) * ∫ w, e w ^ 2 ≤ weilForm (n : ℝ) e := by
  set ω := R - r with hωdef
  have hω : 0 < ω := by rw [hωdef]; linarith
  set ℓ := Real.log (1 / (2 * ω)) with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hpi := Real.pi_pos
  -- 2ωℓ < 1
  have h2ω : 0 < 2 * ω := by positivity
  have hℓle : ℓ ≤ 1 / (2 * ω) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hprod : 2 * ω * ℓ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hℓle h2ω.le
    have e1 : 2 * ω * (1 / (2 * ω) - 1) = 1 - 2 * ω := by field_simp
    nlinarith
  set T : ℝ := 2 / (2 * ω * ℓ) with hTdef
  have hT : 2 ≤ T := by
    rw [hTdef, le_div_iff₀ (by positivity)]; nlinarith
  have hT2 : T / 2 = (1 / (2 * ω)) / ℓ := by rw [hTdef]; field_simp
  have hlogT : Real.log (T / 2) = ℓ - Real.log ℓ := by
    rw [hT2, Real.log_div (by positivity) hℓ0.ne']
  have hTω : T * (2 * ω) = 2 / ℓ := by rw [hTdef]; field_simp
  have hlogℓ : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have hpen : (1 / 2) * Real.log (T / 2) * T * (2 * ω) / Real.pi ≤ 1 / Real.pi := by
    rw [div_le_div_iff_of_pos_right hpi, mul_assoc, hTω, hlogT]
    rw [show (1 / 2 : ℝ) * (ℓ - Real.log ℓ) * (2 / ℓ) = (ℓ - Real.log ℓ) / ℓ by field_simp]
    rw [div_le_one hℓ0]; linarith
  have hmain := weilForm_shell hn he heM hr hrR.le hin hout hw hlow hT
  rw [← hωdef] at hmain
  have hJ : 0 ≤ ∫ w, e w ^ 2 := integral_nonneg fun w => sq_nonneg _
  refine le_trans ?_ hmain
  apply mul_le_mul_of_nonneg_right _ hJ
  rw [hlogT] at hpen ⊢
  linarith

/-! ## The Weil form is a quadratic form on windows

Copied from `intake/raw/plans_2026-11-08/null_window/NullWindow.lean` (commit `b0099cea`, read end to end), since intake
files are not modules. -/

/-- The cross-correlation `C_{g,h}(u) = ∫ g(w) h(w + u) dw`. -/
noncomputable def cross (g h : ℝ → ℝ) (u : ℝ) : ℝ := ∫ w, g w * h (w + u)

/-- The polarised Weil form: `B_x(g, h) = 2 M₀(g) M₀(h) + (1/π) ∫₀^∞ ĝ ĥ k − Σ_{n ≤ x} Λ(n) n^{-1/2} (C_{g,h} + C_{h,g})(log n)`. -/
noncomputable def weilB (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  2 * poleMoment g * poleMoment h
    + (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
    - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
        (cross g h (Real.log (n : ℝ)) + cross h g (Real.log (n : ℝ)))

section Quadratic

variable {y : ℝ} {g h : ℝ → ℝ}

lemma isWindow_add (hg : IsWindow y g) (hh : IsWindow y h) (c : ℝ) :
    IsWindow y (fun w => g w + c * h w) where
  smooth := hg.smooth.add (contDiff_const.mul hh.smooth)
  even := fun w => by simp only [hg.even w, hh.even w]
  support := fun w hw => by simp only [hg.support w hw, hh.support w hw, mul_zero, add_zero]

lemma poleMoment_add (hg : IsWindow y g) (hh : IsWindow y h) (c : ℝ) :
    poleMoment (fun w => g w + c * h w) = poleMoment g + c * poleMoment h := by
  unfold poleMoment
  have h1 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.exp (-w / 2)) (by fun_prop)
  have h2 := RH.Thesis.CC.integrable_mul_cont hh (f := fun w => Real.exp (-w / 2)) (by fun_prop)
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul c)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only; ring

lemma cosTransform_add (hg : IsWindow y g) (hh : IsWindow y h) (c τ : ℝ) :
    cosTransform (fun w => g w + c * h w) τ = cosTransform g τ + c * cosTransform h τ := by
  unfold cosTransform
  have h1 := RH.Thesis.CC.integrable_mul_cont hg (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have h2 := RH.Thesis.CC.integrable_mul_cont hh (f := fun w => Real.cos (τ * w)) (by fun_prop)
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul c)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only; ring

lemma integrable_shift_mul (hg : IsWindow y g) (hh : IsWindow y h) (u : ℝ) :
    Integrable (fun w => g w * h (w + u)) :=
  RH.Thesis.CC.integrable_mul_cont hg (hh.smooth.continuous.comp (continuous_id.add continuous_const))

lemma autocorr_add (hg : IsWindow y g) (hh : IsWindow y h) (c u : ℝ) :
    autocorr (fun w => g w + c * h w) u
      = autocorr g u + c * (cross g h u + cross h g u) + c ^ 2 * autocorr h u := by
  unfold autocorr cross
  have hgg := integrable_shift_mul hg hg u
  have hgh := integrable_shift_mul hg hh u
  have hhg := integrable_shift_mul hh hg u
  have hhh := integrable_shift_mul hh hh u
  have hpt : (fun w => (g w + c * h w) * (g (w + u) + c * h (w + u)))
      = fun w => g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u)) + c ^ 2 * (h w * h (w + u)) := by
    funext w; ring
  show ∫ w, (g w + c * h w) * (g (w + u) + c * h (w + u)) = _
  have hA : Integrable (fun w => g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u))) :=
    hgg.add ((hgh.add hhg).const_mul c)
  have e1 : (∫ w, g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u)) + c ^ 2 * (h w * h (w + u)))
      = (∫ w, g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u))) + ∫ w, c ^ 2 * (h w * h (w + u)) :=
    integral_add hA (hhh.const_mul _)
  have e2 : (∫ w, g w * g (w + u) + c * (g w * h (w + u) + h w * g (w + u)))
      = (∫ w, g w * g (w + u)) + ∫ w, c * (g w * h (w + u) + h w * g (w + u)) :=
    integral_add hgg ((hgh.add hhg).const_mul c)
  have e3 : (∫ w, g w * h (w + u) + h w * g (w + u)) = (∫ w, g w * h (w + u)) + ∫ w, h w * g (w + u) :=
    integral_add hgh hhg
  rw [hpt, e1, e2, integral_const_mul, integral_const_mul, e3]

lemma integrableOn_cross_arch (hg : IsWindow y g) (hh : IsWindow y h) :
    IntegrableOn (fun τ => cosTransform g τ * cosTransform h τ * archKernel τ) (Ioi 0) := by
  have hG := (RH.Bet.integrableOn_sq_arch hg).norm
  have hH := (RH.Bet.integrableOn_sq_arch hh).norm
  have hc : Continuous (cosTransform g) := by
    unfold cosTransform
    exact continuous_of_dominated (bound := fun w => |g w|)
      (fun τ => (RH.Thesis.CC.integrable_mul_cont hg (f := fun v => Real.cos (τ * v)) (by fun_prop)).aestronglyMeasurable)
      (fun τ => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      ((RH.Thesis.CC.integrable_mul_cont hg (f := fun _ => (1 : ℝ)) continuous_const).abs.congr
        (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by fun_prop)
  have hc' : Continuous (cosTransform h) := by
    unfold cosTransform
    exact continuous_of_dominated (bound := fun w => |h w|)
      (fun τ => (RH.Thesis.CC.integrable_mul_cont hh (f := fun v => Real.cos (τ * v)) (by fun_prop)).aestronglyMeasurable)
      (fun τ => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      ((RH.Thesis.CC.integrable_mul_cont hh (f := fun _ => (1 : ℝ)) continuous_const).abs.congr
        (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by fun_prop)
  have hk : Continuous archKernel := RH.ArchEnclosure.continuous_archKernel
  refine ((hG.add hH).div_const 2).mono' ?_ (Filter.Eventually.of_forall fun τ => ?_)
  · exact ((hc.mul hc').mul hk).aestronglyMeasurable.restrict
  · simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (cosTransform g τ)),
      abs_of_nonneg (sq_nonneg (cosTransform h τ))]
    have := two_mul_le_add_sq |cosTransform g τ| |cosTransform h τ|
    rw [sq_abs, sq_abs] at this
    have hkn := abs_nonneg (archKernel τ)
    nlinarith

/-- **The Weil form is quadratic on windows**: `W_x(g + c h) = W_x(g) + 2c B_x(g, h) + c² W_x(h)`. -/
theorem weilForm_add (x : ℝ) (hg : IsWindow y g) (hh : IsWindow y h) (c : ℝ) :
    weilForm x (fun w => g w + c * h w) = weilForm x g + 2 * c * weilB x g h + c ^ 2 * weilForm x h := by
  have hG := RH.Bet.integrableOn_sq_arch hg
  have hH := RH.Bet.integrableOn_sq_arch hh
  have hX := integrableOn_cross_arch hg hh
  have harch : (∫ τ in Ioi (0 : ℝ), cosTransform (fun w => g w + c * h w) τ ^ 2 * archKernel τ)
      = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + 2 * c * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
        + c ^ 2 * (∫ τ in Ioi (0 : ℝ), cosTransform h τ ^ 2 * archKernel τ) := by
    have hpt : ∀ τ, cosTransform (fun w => g w + c * h w) τ ^ 2 * archKernel τ
        = cosTransform g τ ^ 2 * archKernel τ + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ)
          + c ^ 2 * (cosTransform h τ ^ 2 * archKernel τ) := by
      intro τ; rw [cosTransform_add hg hh]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hpt τ)]
    have e1 : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
          + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ)
          + c ^ 2 * (cosTransform h τ ^ 2 * archKernel τ))
        = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
            + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ))
          + ∫ τ in Ioi (0 : ℝ), c ^ 2 * (cosTransform h τ ^ 2 * archKernel τ) :=
      integral_add (hG.add (hX.const_mul _)) (hH.const_mul _)
    have e2 : (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
            + 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ))
        = (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
          + ∫ τ in Ioi (0 : ℝ), 2 * c * (cosTransform g τ * cosTransform h τ * archKernel τ) :=
      integral_add hG (hX.const_mul _)
    rw [e1, e2, integral_const_mul, integral_const_mul]
  have hprime : primeComb x (fun w => g w + c * h w)
      = primeComb x g + c * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
          (cross g h (Real.log (n : ℝ)) + cross h g (Real.log (n : ℝ))) + c ^ 2 * primeComb x h := by
    unfold primeComb
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [autocorr_add hg hh]
    ring
  unfold weilForm weilB
  rw [poleMoment_add hg hh, harch, hprime]
  ring

end Quadratic

/-! ## The cross-term reduction -/

/-- A real quadratic `Wa + 2tB + t² We` with `Wa, We ≥ 0` is nonnegative for every `t` exactly when `B² ≤ Wa We`. -/
lemma quad_nonneg_iff {Wa We B : ℝ} (ha : 0 ≤ Wa) (he : 0 ≤ We) :
    (∀ t : ℝ, 0 ≤ Wa + 2 * t * B + t ^ 2 * We) ↔ B ^ 2 ≤ Wa * We := by
  constructor
  · intro h
    have hd := discrim_le_zero (a := We) (b := 2 * B) (c := Wa) fun t => by
      have := h t; nlinarith [this]
    unfold discrim at hd
    nlinarith
  · intro h t
    rcases he.eq_or_lt with h0 | hpos
    · have hB2 : B ^ 2 = 0 := le_antisymm (by rw [← h0, mul_zero] at h; exact h) (sq_nonneg B)
      have hB : B = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hB2
      rw [hB, ← h0]; nlinarith
    · have : 0 ≤ We * (Wa + 2 * t * B + t ^ 2 * We) := by nlinarith [sq_nonneg (We * t + B)]
      exact (mul_nonneg_iff_of_pos_left hpos).mp this

lemma isWindow_mono {y y' : ℝ} (hy : 0 < y) (hyy : y ≤ y') {g : ℝ → ℝ} (hg : IsWindow y g) : IsWindow y' g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (lt_of_le_of_lt (by have := Real.log_le_log hy hyy; linarith) hw)⟩

/-- Positivity of the fixed form `W_n` on photon-free windows of level `y`. -/
def PosAt (n y : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm n g

/-- A **shell window at step `n`**: a photon-free window of level `n + 1` vanishing on `|w| < log(n − ½)/2`. -/
def ShellWindow (n : ℕ) (e : ℝ → ℝ) : Prop :=
  IsWindow ((n : ℝ) + 1) e ∧ poleMoment e = 0 ∧ ∀ w, |w| < Real.log ((n : ℝ) - 1 / 2) / 2 → e w = 0

/-- **The cross-term inequality at step `n`**: every photon-free level-`n` window `a` and shell window `e` have
`B_n(a, e)² ≤ W_n(a) W_n(e)`. -/
def CrossBound (n : ℕ) : Prop :=
  ∀ a e : ℝ → ℝ, IsWindow (n : ℝ) a → poleMoment a = 0 → ShellWindow n e →
    weilB (n : ℝ) a e ^ 2 ≤ weilForm (n : ℝ) a * weilForm (n : ℝ) e

/-- Positivity at level `n + 1` gives the cross-term inequality. -/
theorem crossBound_of_posAt {n : ℕ} (hn : 2 ≤ n) (h : PosAt (n : ℝ) ((n : ℝ) + 1)) : CrossBound n := by
  intro a e ha haM ⟨he, heM, _⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha' : IsWindow ((n : ℝ) + 1) a := isWindow_mono hn0 (by linarith) ha
  have hWa := h a ha' haM
  have hWe := h e he heM
  refine (quad_nonneg_iff hWa hWe).mp fun t => ?_
  rw [← weilForm_add (n : ℝ) ha' he t]
  exact h _ (isWindow_add ha' he t) (by rw [poleMoment_add ha' he, haM, heM]; ring)

/-- The cross-term inequality, positivity at level `n` and positivity on shell windows give positivity at level
`n + 1`, provided every photon-free level-`(n+1)` window splits into a level-`n` part and a shell part. -/
theorem posAt_of_crossBound_split {n : ℕ} (hn : 2 ≤ n)
    (hsplit : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ a e : ℝ → ℝ, IsWindow (n : ℝ) a ∧ poleMoment a = 0 ∧ IsWindow ((n : ℝ) + 1) e ∧ poleMoment e = 0 ∧
        (∀ w, |w| < Real.log ((n : ℝ) - 1 / 2) / 2 → e w = 0) ∧ ∀ w, g w = a w + e w)
    (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) (hS : ∀ e, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e)
    (hC : CrossBound n) : PosAt (n : ℝ) ((n : ℝ) + 1) := by
  intro g hg hgM
  obtain ⟨a, e, ha, haM, he, heM, hin, hge⟩ := hsplit g hg hgM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha' : IsWindow ((n : ℝ) + 1) a := isWindow_mono hn0 (by linarith) ha
  have hsh : ShellWindow n e := ⟨he, heM, hin⟩
  have hWa := hPF a ha haM
  have hWe := hS e hsh
  have hq := (quad_nonneg_iff hWa hWe).mpr (hC a e ha haM hsh) 1
  have hg' : g = fun w => a w + 1 * e w := by funext w; rw [hge w, one_mul]
  rw [hg', weilForm_add (n : ℝ) ha' he 1]
  linarith

/-! ## The shell at step `n`: width and margin -/

/-- Half the log-width of the shell added from level `n` to level `n + 1`: `ω_n = (log(n+1) − log(n − ½))/2`. -/
noncomputable def shellWidth (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - 1 / 2)) / 2

/-- `ℓ_n = log(1/(2 ω_n))`. -/
noncomputable def shellLog (n : ℕ) : ℝ := Real.log (1 / (2 * shellWidth n))

/-- The shell margin `c_n = ½(ℓ_n − log ℓ_n) − 5.39 − 1/π − 2Λ(n)/√n`. -/
noncomputable def shellMargin (n : ℕ) : ℝ :=
  (1 / 2) * (shellLog n - Real.log (shellLog n)) - 5.39 - 1 / Real.pi - 2 * (Λ n / Real.sqrt (n : ℝ))

/-- `2 ω_n = log((n+1)/(n − ½))`. -/
theorem margin_two_mul_shellWidth {n : ℕ} (hn : 2 ≤ n) :
    2 * shellWidth n = Real.log (((n : ℝ) + 1) / ((n : ℝ) - 1 / 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.log_div (by linarith) (by linarith)]
  unfold shellWidth
  ring

theorem shellWidth_pos {n : ℕ} (hn : 2 ≤ n) : 0 < shellWidth n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold shellWidth
  have : Real.log ((n : ℝ) - 1 / 2) < Real.log ((n : ℝ) + 1) :=
    Real.log_lt_log (by linarith) (by linarith)
  linarith

theorem shellWidth_lt_log_two {n : ℕ} (hn : 2 ≤ n) : shellWidth n < Real.log 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log ((n : ℝ) - 1 / 2) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  unfold shellWidth
  linarith

/-- `2 ω_n ≤ 3/(2n − 1)`. -/
theorem margin_two_mul_shellWidth_le {n : ℕ} (hn : 2 ≤ n) :
    2 * shellWidth n ≤ 3 / (2 * (n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [margin_two_mul_shellWidth hn]
  have hpos : 0 < ((n : ℝ) + 1) / ((n : ℝ) - 1 / 2) := by
    apply div_pos <;> linarith
  have hd : (n : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hd2 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  refine (Real.log_le_sub_one_of_pos hpos).trans (le_of_eq ?_)
  rw [div_sub_one hd, div_eq_div_iff hd hd2]
  ring

/-- `22 ≤ ℓ_n` for `n ≥ 10¹⁰`. -/
theorem margin_shellLog_ge {n : ℕ} (hn : 10 ^ 10 ≤ n) : 22 ≤ shellLog n := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have hw := shellWidth_pos hn2
  have hle := margin_two_mul_shellWidth_le hn2
  have h2w : 0 < 2 * shellWidth n := by linarith
  have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hinv : (2 * (n : ℝ) - 1) / 3 ≤ 1 / (2 * shellWidth n) := by
    have := one_div_le_one_div_of_le h2w hle
    simpa [one_div_div] using this
  unfold shellLog
  rw [Real.le_log_iff_exp_le (by positivity)]
  refine le_trans ?_ hinv
  have he : Real.exp 22 ≤ (2.7182818286 : ℝ) ^ 22 := by
    rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 22
  refine he.trans ?_
  have : (2.7182818286 : ℝ) ^ 22 ≤ (2 * (10 : ℝ) ^ 10 - 1) / 3 := by norm_num
  refine this.trans ?_
  linarith

theorem one_le_shellLog {n : ℕ} (hn : 10 ^ 10 ≤ n) : 1 ≤ shellLog n := by
  have := margin_shellLog_ge hn
  linarith

/-- For `ℓ ≥ 22`, `ℓ − log ℓ ≥ 14`. -/
theorem margin_sub_log_ge {l : ℝ} (hl : 22 ≤ l) : 14 ≤ l - Real.log l := by
  set s := Real.sqrt l with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg l
  have hsq : s ^ 2 = l := Real.sq_sqrt (by linarith)
  have hspos : 0 < s := by nlinarith
  have hlog : Real.log l = 2 * Real.log s := by
    rw [hs, Real.log_sqrt (by linarith)]
    ring
  have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hspos
  rw [hlog, ← hsq]
  nlinarith

/-- `log x ≤ √x / 20` for `x ≥ 10¹⁰`. -/
theorem margin_log_le_sqrt {x : ℝ} (hx : 10 ^ 10 ≤ x) : Real.log x ≤ Real.sqrt x / 20 := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  set t := Real.sqrt x with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg x
  have htsq : t ^ 2 = x := Real.sq_sqrt hx0
  have ht5 : (10 : ℝ) ^ 5 ≤ t := by nlinarith
  set u := Real.sqrt t with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg t
  have husq : u ^ 2 = t := Real.sq_sqrt ht0
  have hu300 : (300 : ℝ) ≤ u := by nlinarith
  have hlogx : Real.log x = 4 * Real.log u := by
    rw [hu, Real.log_sqrt ht0, ht, Real.log_sqrt hx0]
    ring
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [hlogx, ← husq]
  nlinarith

/-- `2 Λ(n)/√n ≤ 1/10` for `n ≥ 10¹⁰`. -/
theorem margin_vonMangoldt_term_le {n : ℕ} (hn : 10 ^ 10 ≤ n) :
    2 * (Λ n / Real.sqrt (n : ℝ)) ≤ 1 / 10 := by
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hlog := margin_log_le_sqrt hn'
  have : Λ n / Real.sqrt (n : ℝ) ≤ 1 / 20 := by
    rw [div_le_iff₀ hsqrt]
    linarith
  linarith

theorem shellMargin_pos {n : ℕ} (hn : 10 ^ 10 ≤ n) : 0 < shellMargin n := by
  have h1 := margin_sub_log_ge (margin_shellLog_ge hn)
  have h2 := margin_vonMangoldt_term_le hn
  have h3 : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_three
  unfold shellMargin
  linarith

/-! ## The split of a level-`(n+1)` window -/

/-! ## Linearity of the pole moment on windows -/

theorem split_poleMoment_add {x y : ℝ} {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow y h) (k : ℝ) :
    poleMoment (fun w => f w + k * h w) = poleMoment f + k * poleMoment h := by
  unfold poleMoment
  have e : ∀ w : ℝ, (f w + k * h w) * Real.exp (-w / 2)
      = f w * Real.exp (-w / 2) + k * (h w * Real.exp (-w / 2)) := fun w => by ring
  simp_rw [e]
  rw [integral_add (RH.Thesis.CC.integrable_mul_cont hf (f := fun w => Real.exp (-w / 2)) (by fun_prop))
    ((RH.Thesis.CC.integrable_mul_cont hh (f := fun w => Real.exp (-w / 2)) (by fun_prop)).const_mul k),
    integral_const_mul]

theorem split_poleMoment_sub {x y : ℝ} {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow y h) (k : ℝ) :
    poleMoment (fun w => f w - k * h w) = poleMoment f - k * poleMoment h := by
  have e : (fun w => f w - k * h w) = fun w => f w + (-k) * h w := by funext w; ring
  rw [e, split_poleMoment_add hf hh (-k)]; ring

theorem split_poleMoment_sub_fun {x y : ℝ} {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow y h) :
    poleMoment (fun w => f w - h w) = poleMoment f - poleMoment h := by
  have e : (fun w => f w - h w) = fun w => f w - 1 * h w := by funext w; ring
  rw [e, split_poleMoment_sub hf hh 1]; ring

/-! ## Windows: monotonicity in the level, sums -/

theorem split_isWindow_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw =>
    hg.support w (lt_of_le_of_lt (by have := Real.log_le_log hx hxy; linarith) hw)⟩

theorem split_isWindow_add {x : ℝ} {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow x h) (k : ℝ) :
    IsWindow x (fun w => f w + k * h w) :=
  ⟨hf.smooth.add (contDiff_const.mul hh.smooth),
    fun w => by show f (-w) + k * h (-w) = f w + k * h w; rw [hf.even, hh.even],
    fun w hw => by show f w + k * h w = 0; rw [hf.support w hw, hh.support w hw]; ring⟩

theorem split_isWindow_sub {x : ℝ} {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow x h) (k : ℝ) :
    IsWindow x (fun w => f w - k * h w) :=
  ⟨hf.smooth.sub (contDiff_const.mul hh.smooth),
    fun w => by show f (-w) - k * h (-w) = f w - k * h w; rw [hf.even, hh.even],
    fun w hw => by show f w - k * h w = 0; rw [hf.support w hw, hh.support w hw]; ring⟩

/-! ## The even cutoff: `1` on `|w| ≤ rIn`, `0` on `|w| ≥ rOut` -/

/-- The even symmetrisation `w ↦ (φ w + φ (-w)) / 2` of a smooth bump centred at `0`. -/
noncomputable def split_cut (φ : ContDiffBump (0 : ℝ)) (w : ℝ) : ℝ := (φ w + φ (-w)) / 2

theorem split_cut_smooth (φ : ContDiffBump (0 : ℝ)) : ContDiff ℝ (⊤ : ℕ∞) (split_cut φ) := by
  unfold split_cut
  exact (φ.contDiff.add (φ.contDiff.comp contDiff_neg)).div_const 2

theorem split_cut_even (φ : ContDiffBump (0 : ℝ)) (w : ℝ) : split_cut φ (-w) = split_cut φ w := by
  unfold split_cut; rw [neg_neg, add_comm]

theorem split_cut_one (φ : ContDiffBump (0 : ℝ)) {w : ℝ} (h : |w| ≤ φ.rIn) : split_cut φ w = 1 := by
  unfold split_cut
  rw [φ.one_of_mem_closedBall (x := w) (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact h),
    φ.one_of_mem_closedBall (x := -w)
      (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg]; exact h)]
  norm_num

theorem split_cut_zero (φ : ContDiffBump (0 : ℝ)) {w : ℝ} (h : φ.rOut ≤ |w|) : split_cut φ w = 0 := by
  unfold split_cut
  rw [φ.zero_of_le_dist (x := w) (by rw [Real.dist_eq, sub_zero]; exact h),
    φ.zero_of_le_dist (x := -w) (by rw [Real.dist_eq, sub_zero, abs_neg]; exact h)]
  norm_num

/-- Cutting a window by the cutoff gives a window at any level `y` with `rOut ≤ log y / 2`. -/
theorem split_cut_mul_window {x y : ℝ} (φ : ContDiffBump (0 : ℝ)) (hφ : φ.rOut ≤ Real.log y / 2)
    {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y (fun w => split_cut φ w * g w) :=
  ⟨(split_cut_smooth φ).mul hg.smooth,
    fun w => by show split_cut φ (-w) * g (-w) = split_cut φ w * g w; rw [split_cut_even, hg.even],
    fun w hw => by show split_cut φ w * g w = 0; rw [split_cut_zero φ (hφ.trans hw.le)]; ring⟩

theorem split_sub_cut_window {x : ℝ} (φ : ContDiffBump (0 : ℝ)) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow x (fun w => g w - split_cut φ w * g w) :=
  ⟨hg.smooth.sub ((split_cut_smooth φ).mul hg.smooth),
    fun w => by
      show g (-w) - split_cut φ (-w) * g (-w) = g w - split_cut φ w * g w
      rw [split_cut_even, hg.even],
    fun w hw => by show g w - split_cut φ w * g w = 0; rw [hg.support w hw]; ring⟩

theorem split_sub_cut_inner (φ : ContDiffBump (0 : ℝ)) (g : ℝ → ℝ) {w : ℝ} (h : |w| ≤ φ.rIn) :
    g w - split_cut φ w * g w = 0 := by
  rw [split_cut_one φ h]; ring

/-! ## The shell bump: even, nonnegative, supported in `s < |w| < r` -/

/-- The even symmetrisation `w ↦ φ w + φ (-w)` of a smooth bump centred at `c`. -/
noncomputable def split_shell {c : ℝ} (φ : ContDiffBump c) (w : ℝ) : ℝ := φ w + φ (-w)

theorem split_shell_smooth {c : ℝ} (φ : ContDiffBump c) : ContDiff ℝ (⊤ : ℕ∞) (split_shell φ) :=
  φ.contDiff.add (φ.contDiff.comp contDiff_neg)

theorem split_shell_even {c : ℝ} (φ : ContDiffBump c) (w : ℝ) : split_shell φ (-w) = split_shell φ w := by
  unfold split_shell; rw [neg_neg, add_comm]

theorem split_shell_nonneg {c : ℝ} (φ : ContDiffBump c) (w : ℝ) : 0 ≤ split_shell φ w :=
  add_nonneg φ.nonneg φ.nonneg

theorem split_shell_pos_center {c : ℝ} (φ : ContDiffBump c) : 0 < split_shell φ c := by
  unfold split_shell
  have : 0 < φ c := φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)
  linarith [φ.nonneg (x := -c)]

theorem split_shell_zero {c : ℝ} (φ : ContDiffBump c) {w : ℝ} (h1 : φ.rOut ≤ |w - c|)
    (h2 : φ.rOut ≤ |-w - c|) : split_shell φ w = 0 := by
  unfold split_shell
  rw [φ.zero_of_le_dist (x := w) (by rw [Real.dist_eq]; exact h1),
    φ.zero_of_le_dist (x := -w) (by rw [Real.dist_eq]; exact h2)]
  ring

/-- Bump centred at `(s + r) / 2` with radii `(r − s)/4 < (r − s)/2`. -/
noncomputable def split_shellPhi {s r : ℝ} (hsr : s < r) : ContDiffBump ((s + r) / 2) :=
  ⟨(r - s) / 4, (r - s) / 2, by linarith, by linarith⟩

theorem split_shellPhi_dist {s r : ℝ} (hs : 0 < s) (hsr : s < r) {t : ℝ} (h : |t| ≤ s ∨ r ≤ |t|) :
    (split_shellPhi hsr).rOut ≤ |t - (s + r) / 2| := by
  show (r - s) / 2 ≤ |t - (s + r) / 2|
  rcases h with h | h
  · have := (abs_le.mp h).2
    exact le_trans (by linarith) (neg_le_abs (t - (s + r) / 2))
  · rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h
      exact le_trans (by linarith) (le_abs_self (t - (s + r) / 2))
    · rw [abs_of_neg ht] at h
      exact le_trans (by linarith) (neg_le_abs (t - (s + r) / 2))

theorem split_shellPhi_zero {s r : ℝ} (hs : 0 < s) (hsr : s < r) {w : ℝ} (h : |w| ≤ s ∨ r ≤ |w|) :
    split_shell (split_shellPhi hsr) w = 0 :=
  split_shell_zero _ (split_shellPhi_dist hs hsr h) (split_shellPhi_dist hs hsr (by rwa [abs_neg]))

/-- The shell bump is a window at level `x` when `0 < s < log x / 2`. -/
theorem split_shell_window {x s : ℝ} (hs : 0 < s) (hsx : s < Real.log x / 2) :
    IsWindow x (split_shell (split_shellPhi hsx)) :=
  ⟨split_shell_smooth _, split_shell_even _, fun _w hw => split_shellPhi_zero hs hsx (Or.inr hw.le)⟩

theorem split_shell_pole_pos {x s : ℝ} (hs : 0 < s) (hsx : s < Real.log x / 2) :
    0 < poleMoment (split_shell (split_shellPhi hsx)) := by
  unfold poleMoment
  have hcs : HasCompactSupport (split_shell (split_shellPhi hsx)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (Real.log x / 2)) fun _w hw => by
      apply split_shellPhi_zero hs hsx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
      exact Or.inr hw.le
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (s + Real.log x / 2) / 2)
    ((split_shell_smooth _).continuous.mul (by fun_prop)) hcs.mul_right
    (fun w => mul_nonneg (split_shell_nonneg _ w) (Real.exp_pos _).le) ?_
  exact (mul_pos (split_shell_pos_center _) (Real.exp_pos _)).ne'

/-! ## The split -/

theorem shell_split {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) (hgM : poleMoment g = 0) :
    ∃ a e : ℝ → ℝ, IsWindow (n : ℝ) a ∧ poleMoment a = 0 ∧ IsWindow ((n : ℝ) + 1) e ∧ poleMoment e = 0 ∧
      (∀ w, |w| < Real.log ((n : ℝ) - 1 / 2) / 2 → e w = 0) ∧ ∀ w, g w = a w + e w := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 0 < Real.log ((n : ℝ) - 1 / 2) / 2 := by
    have := Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ) - 1 / 2); linarith
  have hsρ : Real.log ((n : ℝ) - 1 / 2) / 2 < Real.log (n : ℝ) / 2 := by
    have := Real.log_lt_log (by linarith : (0 : ℝ) < (n : ℝ) - 1 / 2) (by linarith : (n : ℝ) - 1 / 2 < n)
    linarith
  let φ : ContDiffBump (0 : ℝ) := ⟨_, _, hs, hsρ⟩
  have hφin : φ.rIn = Real.log ((n : ℝ) - 1 / 2) / 2 := rfl
  have hφout : φ.rOut = Real.log (n : ℝ) / 2 := rfl
  have ha₀ : IsWindow (n : ℝ) (fun w => split_cut φ w * g w) := split_cut_mul_window φ hφout.le hg
  have he₀ : IsWindow ((n : ℝ) + 1) (fun w => g w - split_cut φ w * g w) := split_sub_cut_window φ hg
  have hψ : IsWindow (n : ℝ) (split_shell (split_shellPhi hsρ)) := split_shell_window hs hsρ
  have hψ1 : IsWindow ((n : ℝ) + 1) (split_shell (split_shellPhi hsρ)) :=
    split_isWindow_mono hn0 (by linarith) hψ
  have hψM : 0 < poleMoment (split_shell (split_shellPhi hsρ)) := split_shell_pole_pos hs hsρ
  set ψ := split_shell (split_shellPhi hsρ) with hψdef
  set κ := poleMoment (fun w => g w - split_cut φ w * g w) / poleMoment ψ with hκ
  have hκψ : κ * poleMoment ψ = poleMoment (fun w => g w - split_cut φ w * g w) := by
    rw [hκ]; exact div_mul_cancel₀ _ hψM.ne'
  refine ⟨fun w => split_cut φ w * g w + κ * ψ w, fun w => (g w - split_cut φ w * g w) - κ * ψ w,
    split_isWindow_add ha₀ hψ κ, ?_, split_isWindow_sub he₀ hψ1 κ, ?_, ?_, ?_⟩
  · rw [split_poleMoment_add ha₀ hψ κ, hκψ, split_poleMoment_sub_fun hg ha₀, hgM]; ring
  · rw [split_poleMoment_sub he₀ hψ1 κ, hκψ]; ring
  · intro w hw
    show (g w - split_cut φ w * g w) - κ * ψ w = 0
    have hψw : ψ w = 0 := split_shellPhi_zero hs hsρ (Or.inl hw.le)
    rw [split_sub_cut_inner φ g (by rw [hφin]; exact hw.le), hψw]
    ring
  · intro w
    show g w = (split_cut φ w * g w + κ * ψ w) + ((g w - split_cut φ w * g w) - κ * ψ w)
    ring

/-! ## The shell at step `n` -/

/-- **Shell positivity at step `n`.** For `n ≥ 10¹⁰`, every shell window `e` at step `n` (a photon-free window of
level `n + 1` vanishing on `|w| < log(n − ½)/2`) has `W_n(e) ≥ c_n ∫ e²`, with `c_n = shellMargin n > 0`.
Proof path: `widen_core`; the new support that level `n + 1` adds is positive on its own, so only its coupling to
level `n` is left. -/
theorem shell_pos {n : ℕ} (hn : 10 ^ 10 ≤ n) {e : ℝ → ℝ} (he : ShellWindow n e) :
    shellMargin n * ∫ w, e w ^ 2 ≤ weilForm (n : ℝ) e := by
  obtain ⟨heW, heM, hin⟩ := he
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hRr : Real.log ((n : ℝ) + 1) / 2 - Real.log ((n : ℝ) - 1 / 2) / 2 = shellWidth n := by
    unfold shellWidth; ring
  have hr : 0 < Real.log ((n : ℝ) - 1 / 2) / 2 := by
    have := Real.log_pos (show (1 : ℝ) < n - 1 / 2 by linarith); positivity
  have hrR : Real.log ((n : ℝ) - 1 / 2) / 2 < Real.log ((n : ℝ) + 1) / 2 := by
    have := shellWidth_pos hn2; linarith
  have hout : ∀ w, Real.log ((n : ℝ) + 1) / 2 < |w| → e w = 0 := fun w hw => heW.support w hw
  have hw : Real.log ((n : ℝ) + 1) / 2 - Real.log ((n : ℝ) - 1 / 2) / 2 < Real.log 2 := by
    rw [hRr]; exact shellWidth_lt_log_two hn2
  have hlow : Real.log ((n : ℝ) - 1) < 2 * (Real.log ((n : ℝ) - 1 / 2) / 2) := by
    have : Real.log ((n : ℝ) - 1) < Real.log ((n : ℝ) - 1 / 2) := Real.log_lt_log (by linarith) (by linarith)
    linarith
  have hℓ : 1 ≤ Real.log (1 / (2 * (Real.log ((n : ℝ) + 1) / 2 - Real.log ((n : ℝ) - 1 / 2) / 2))) := by
    rw [hRr]; exact one_le_shellLog hn
  have h := weilForm_shell_margin hn2 heW heM hr hrR hin hout hw hlow hℓ
  rw [hRr] at h
  unfold shellMargin shellLog
  exact h

/-- For `n ≥ 10¹⁰`, `W_n ≥ 0` on every shell window at step `n`.
Proof path: `widen_core`; the shell's self-term. -/
theorem shell_nonneg {n : ℕ} (hn : 10 ^ 10 ≤ n) {e : ℝ → ℝ} (he : ShellWindow n e) : 0 ≤ weilForm (n : ℝ) e :=
  le_trans (mul_nonneg (shellMargin_pos hn).le (integral_nonneg fun _ => sq_nonneg _)) (shell_pos hn he)

/-- **Positivity at level `n + 1` is the cross-term inequality**, for `2 ≤ n`, given positivity at level `n` and on
the shell windows at step `n`.
Proof path: `widen_core`; it restates the step as `B_n(a, e)² ≤ W_n(a) W_n(e)` for level-`n` windows `a` and shell
windows `e`. -/
theorem posAt_succ_iff_crossBound_of_shell {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (hS : ∀ e, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e) : PosAt (n : ℝ) ((n : ℝ) + 1) ↔ CrossBound n :=
  ⟨crossBound_of_posAt hn, posAt_of_crossBound_split hn (fun _ hg hgM => shell_split hn hg hgM) hPF hS⟩

/-- **`widen_core` at step `n ≥ 10¹⁰` is exactly the cross-term inequality**: given `PFLevel n`, `W_n ≥ 0` on every
photon-free window of level `n + 1` if and only if `CrossBound n`.
Proof path: `widen_core`; the shell's self-term is proved, so the step is the coupling alone. -/
theorem posAt_succ_iff_crossBound {n : ℕ} (hn : 10 ^ 10 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    PosAt (n : ℝ) ((n : ℝ) + 1) ↔ CrossBound n :=
  posAt_succ_iff_crossBound_of_shell (le_trans (by norm_num) hn) hPF fun _ he => shell_nonneg hn he

/-- **The relative cross bound suffices.** For `n ≥ 10¹⁰` and `PFLevel n`, if
`B_n(a, e)² ≤ c_n W_n(a) ∫ e²` for every photon-free level-`n` window `a` and shell window `e`, then `CrossBound n`.
Proof path: `widen_core`; a sufficient form of the coupling inequality, with the shell margin in place of `W_n(e)`. -/
theorem crossBound_of_relative {n : ℕ} (hn : 10 ^ 10 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (h : ∀ a e : ℝ → ℝ, IsWindow (n : ℝ) a → poleMoment a = 0 → ShellWindow n e →
      weilB (n : ℝ) a e ^ 2 ≤ shellMargin n * weilForm (n : ℝ) a * ∫ w, e w ^ 2) : CrossBound n := by
  intro a e ha haM he
  have hWa := hPF a ha haM
  calc weilB (n : ℝ) a e ^ 2 ≤ shellMargin n * weilForm (n : ℝ) a * ∫ w, e w ^ 2 := h a e ha haM he
    _ = weilForm (n : ℝ) a * (shellMargin n * ∫ w, e w ^ 2) := by ring
    _ ≤ weilForm (n : ℝ) a * weilForm (n : ℝ) e := mul_le_mul_of_nonneg_left (shell_pos hn he) hWa

/-- **`widen_core`'s conclusion at step `n ≥ 10¹⁰` from the cross-term inequality**, in the shape of
`RH.Stitch.TransferStep.widen_core`.
Proof path: `widen_core`; it is the open statement with its one remaining input named. -/
theorem widen_core_of_crossBound (n : ℕ) (hn : 10 ^ 10 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (hC : CrossBound n) (g : ℝ → ℝ) (hg : IsWindow ((n : ℝ) + 1) g) (hgM : poleMoment g = 0) :
    0 ≤ weilForm (n : ℝ) g :=
  (posAt_succ_iff_crossBound hn h).mpr hC g hg hgM

end RH.Connections.WidenShell
