-- VENDORED from intake/raw/plans_2026-11-20/level_join/FirstRung.lean@1d36b0bb8 (whole file; commit 1d36b0bb8, plans 2026-11-20/level join: FirstRung): the module laid out at Gate A as Plans.Nov20.FirstRung, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov03.FillM3M7
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Bet_archKernel_ge_zero_val
import Theorems.Thm_RH_Thesis_CC_Band_kappaq_le
import Theorems.Thm_RH_ArchEnclosure_archKernel_mono
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Vendor.Nov20.LatchClose
import Definitions.Def_U64_LatchClose

/-!
# FirstRung — the one-prime bound at `q = 2` below level `5`

On the latch's side conditions at `q = 2` (`Side 2 y v`: `v` and `T₂ v = √2 (v(· + log 2) + v(· − log 2))` windows of
level `y`, `v` pole-free), `v` lives in `|w| ≤ log y / 2 − log 2`. Up to level `4` that forces `v = 0`; for `4 < y < 5`
the deficit `zetaDeficit 2 y v = 8 W(v) − W(T₂ v)` is `(8/π) ∫₀^∞ v̂² k sin²(τ log 2) + 2 log 2 · ∫ v²` (only the prime power
`4` meets `T₂ v`), and the pole-free condition makes `v̂` small at low frequency, so the deficit is at least `½ ∫ v²`.
On the whole rung the window vanishes at `log m` for every `m ≥ 2`, so the thesis's φ⁴ lower form is `0`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.LatchClose.FirstRung

open MeasureTheory Set RH.Thesis RH.BrandtLatch RH.BoundGivesHeat
open scoped ArithmeticFunction

local notation "L2" => Real.log 2

/-! ## The support on the rung -/

lemma heckeW_two_apply_vendored (v : ℝ → ℝ) (w : ℝ) :
    RH.NaturalHodge.heckeW 2 v w = Real.sqrt 2 * (v (w + L2) + v (w - L2)) := by
  simp [RH.NaturalHodge.heckeW]

/-- If `v` and `T₂ v` are windows of level `y`, then `v` vanishes outside `|w| ≤ log y / 2 − log 2`. Proof path: the
support the whole rung is read from. -/
theorem support_of_side_vendored {y : ℝ} {v : ℝ → ℝ} (hv : IsWindow y v) (hTv : IsWindow y (RH.NaturalHodge.heckeW 2 v))
    (u : ℝ) (hu : Real.log y / 2 - L2 < |u|) : v u = 0 := by
  have hL : 0 < L2 := Real.log_pos one_lt_two
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rcases lt_abs.1 hu with h | h
  · have h1 := hTv.support (u + L2) (lt_abs.2 (Or.inl (by linarith)))
    have h2 := hv.support (u + L2 + L2) (lt_abs.2 (Or.inl (by linarith)))
    rw [heckeW_two_apply_vendored, h2, add_sub_cancel_right, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs
  · have h1 := hTv.support (u - L2) (lt_abs.2 (Or.inr (by linarith)))
    have h2 := hv.support (u - L2 - L2) (lt_abs.2 (Or.inr (by linarith)))
    rw [heckeW_two_apply_vendored, h2, sub_add_cancel, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hs

lemma log_four_vendored : Real.log 4 = 2 * L2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

/-- Up to level `4` the side conditions at `q = 2` leave only `v = 0`. -/
theorem eq_zero_of_le_four_vendored {y : ℝ} (hy : 0 < y) (hy4 : y ≤ 4) {v : ℝ → ℝ} (hv : IsWindow y v)
    (hTv : IsWindow y (RH.NaturalHodge.heckeW 2 v)) : v = 0 := by
  have hly : Real.log y ≤ 2 * L2 := log_four_vendored ▸ Real.log_le_log hy hy4
  refine Continuous.ext_on (dense_compl_singleton 0) hv.smooth.continuous continuous_const fun u hu => ?_
  exact support_of_side_vendored hv hTv u (by have := abs_pos.2 (Set.mem_compl_singleton_iff.1 hu); linarith)

lemma weilForm_zero_vendored (y : ℝ) : weilForm y (fun _ => 0) = 0 := by
  simp [weilForm, poleMoment, cosTransform, primeComb, autocorr]

/-- **The rung up to level `4`.** For `y ≤ 4` the side conditions at `q = 2` make the deficit `0`. Proof path: the first
rung of `RamanujanAt 2`, where there is no window to test. -/
theorem zetaDeficit_two_eq_zero_of_le_four {y : ℝ} (hy4 : y ≤ 4) {v : ℝ → ℝ} (h : Side 2 y v) :
    zetaDeficit 2 y v = 0 := by
  obtain ⟨hy, hv, hTv, -⟩ := h
  have h0 := eq_zero_of_le_four_vendored (by linarith) hy4 hv hTv
  subst h0
  have : RH.NaturalHodge.heckeW 2 (0 : ℝ → ℝ) = fun _ => 0 := by funext w; simp [RH.NaturalHodge.heckeW]
  unfold zetaDeficit
  rw [this, show (0 : ℝ → ℝ) = fun _ => 0 from rfl, weilForm_zero_vendored]
  ring

/-! ## Products of separated translates -/

lemma mul_eq_zero_of_far_vendored {v : ℝ → ℝ} {a : ℝ} (hs : ∀ u, a < |u| → v u = 0) {s r : ℝ} (hd : 2 * a < |r - s|) :
    v s * v r = 0 := by
  by_cases h : |s| ≤ a
  · have : |r - s| ≤ |r| + |s| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le r (-s)
    rw [hs r (by linarith), mul_zero]
  · rw [hs s (not_le.1 h), zero_mul]

lemma autocorr_eq_zero_of_far_vendored {v : ℝ → ℝ} {a : ℝ} (hs : ∀ u, a < |u| → v u = 0) {t : ℝ} (ht : 2 * a < |t|) :
    autocorr v t = 0 := by
  unfold autocorr
  have : ∀ w, v w * v (w + t) = 0 := fun w =>
    mul_eq_zero_of_far_vendored hs (by rwa [show w + t - w = t by ring])
  simp [this]

/-- A window supported in `|w| ≤ a` with `2a < log 2` meets no prime power. -/
lemma primeComb_eq_zero_vendored {v : ℝ → ℝ} {a : ℝ} (hs : ∀ u, a < |u| → v u = 0) (ha : 2 * a < L2) (x : ℝ) :
    primeComb x v = 0 := by
  unfold primeComb
  refine Finset.sum_eq_zero fun n hn => ?_
  rcases (Finset.mem_Icc.1 hn).1.eq_or_lt with h | h
  · subst h; simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hl : L2 ≤ Real.log n := Real.log_le_log (by norm_num) h2
    rw [autocorr_eq_zero_of_far_vendored hs (by rw [abs_of_nonneg (by linarith [Real.log_pos one_lt_two])]; linarith),
      mul_zero]

/-! ## Low frequencies of a pole-free window -/

lemma sq_le_of_forall_eps_vendored {N E c : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → 2 * N ≤ ε * E + c / ε) : N ^ 2 ≤ c * E := by
  rcases hN.eq_or_lt with h0 | hNpos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  rcases hE.eq_or_lt with hE0 | hEpos
  · exfalso
    have h1 := h ((c + 1) / N) (by positivity)
    rw [← hE0, mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h2 : c * N / (c + 1) < N := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  · have h1 := h (N / E) (by positivity)
    rw [div_mul_cancel₀ _ hEpos.ne', div_div_eq_mul_div] at h1
    have h3 : N ≤ c * E / N := by linarith
    rw [le_div_iff₀ hNpos] at h3
    nlinarith

lemma abs_cos_sub_cosh_le_vendored {τ T w a : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) (hw : |w| ≤ a) (ha : a ≤ 1) :
    |Real.cos (τ * w) - Real.cosh (w / 2)| ≤ (T ^ 2 / 2 + 1 / 4) * a ^ 2 := by
  have hc1 : 1 - (τ * w) ^ 2 / 2 ≤ Real.cos (τ * w) := Real.one_sub_sq_div_two_le_cos
  have hc2 : Real.cos (τ * w) ≤ 1 := Real.cos_le_one _
  have hh1 : 1 ≤ Real.cosh (w / 2) := Real.one_le_cosh _
  have hh2 : Real.cosh (w / 2) ≤ Real.exp ((w / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have ha0 : 0 ≤ a := (abs_nonneg w).trans hw
  have hw2 : w ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hsm : |(w / 2) ^ 2 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have he := Real.abs_exp_sub_one_le hsm
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (w / 2) ^ 2 / 2)] at he
  have he' : Real.exp ((w / 2) ^ 2 / 2) - 1 ≤ 2 * ((w / 2) ^ 2 / 2) := (le_abs_self _).trans he
  have hτ2 : τ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  have hp : τ ^ 2 * w ^ 2 ≤ T ^ 2 * a ^ 2 := mul_le_mul hτ2 hw2 (sq_nonneg w) (sq_nonneg T)
  rw [abs_le]; constructor
  · have : (τ * w) ^ 2 = τ ^ 2 * w ^ 2 := by ring
    nlinarith
  · nlinarith [sq_nonneg T, sq_nonneg a]

/-- **Low frequencies.** For an even pole-free `v` vanishing outside `|w| ≤ a ≤ 1` and `0 ≤ τ ≤ T`:
`v̂(τ)² ≤ 2a ((T²/2 + 1/4) a²)² ∫ v²`. The pole-free condition is `∫ v cosh(w/2) = 0`, so
`v̂(τ) = ∫ v (cos τw − cosh(w/2))` and the kernel is `O((τ² + 1/2) w²)`. Proof path: it bounds the negative part of the
archimedean term on the first rung. -/
theorem cosTransform_sq_le_vendored {v : ℝ → ℝ} {a : ℝ} (hc : Continuous v) (hcs : HasCompactSupport v)
    (hs : ∀ u, a < |u| → v u = 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (heven : ∀ w, v (-w) = v w)
    (hm : poleMoment v = 0) {τ T : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) :
    cosTransform v τ ^ 2 ≤ (2 * a * ((T ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2) * ∫ w, v w ^ 2 := by
  set M := (T ^ 2 / 2 + 1 / 4) * a ^ 2 with hMdef
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun w => v w * f w) := fun f hf =>
    RH.Plans.FillM3M7.integrable_cs hc hf hcs
  have hE : Integrable (fun w => v w ^ 2) := by simpa [pow_two] using hint v hc
  have hp : ∫ w, v w * Real.exp (w / 2) = 0 := by
    have h1 := integral_neg_eq_self (fun w => v w * Real.exp (-w / 2)) volume
    simp only [heven, neg_neg] at h1
    rw [h1]; exact hm
  have hch : ∫ w, v w * Real.cosh (w / 2) = 0 := by
    have : (fun w => v w * Real.cosh (w / 2))
        = fun w => (1 / 2) * (v w * Real.exp (w / 2) + v w * Real.exp (-w / 2)) := by
      funext w; rw [Real.cosh_eq, neg_div]; ring
    rw [this, integral_const_mul, integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)), hp]
    rw [show ∫ w, v w * Real.exp (-w / 2) = poleMoment v from rfl, hm]; simp
  have hvhat : cosTransform v τ = ∫ w, v w * (Real.cos (τ * w) - Real.cosh (w / 2)) := by
    have : ∫ w, v w * (Real.cos (τ * w) - Real.cosh (w / 2))
        = cosTransform v τ - ∫ w, v w * Real.cosh (w / 2) := by
      rw [cosTransform, ← integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop))]
      congr 1; funext w; ring
    rw [this, hch, sub_zero]
  have hM0 : 0 ≤ M := by positivity
  have hEnn : 0 ≤ ∫ w, v w ^ 2 := integral_nonneg fun w => sq_nonneg _
  rw [← sq_abs]
  refine sq_le_of_forall_eps_vendored (abs_nonneg _) hEnn (by positivity) fun ε hε => ?_
  set G : ℝ → ℝ := fun w => ε / 2 * v w ^ 2 + (Icc (-a) a).indicator (fun _ => M ^ 2 / (2 * ε)) w with hG
  have hInd : Integrable ((Icc (-a) a).indicator (fun _ : ℝ => M ^ 2 / (2 * ε))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne enorm_ne_top)
  have hGi : Integrable G := (hE.const_mul (ε / 2)).add hInd
  have hGint : ∫ w, G w = ε / 2 * (∫ w, v w ^ 2) + 2 * a * (M ^ 2 / (2 * ε)) := by
    rw [hG, integral_add (hE.const_mul (ε / 2)) hInd, integral_const_mul,
      integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul, max_eq_left (by linarith)]
    ring
  have hpt : ∀ w, |v w * (Real.cos (τ * w) - Real.cosh (w / 2))| ≤ G w := by
    intro w
    by_cases hw : |w| ≤ a
    · have hmem : w ∈ Icc (-a) a := abs_le.1 hw
      simp only [hG, Set.indicator_of_mem hmem]
      have hφ := abs_cos_sub_cosh_le_vendored hτ0 hτ hw ha1
      rw [← hMdef] at hφ
      rw [abs_mul]
      have key : ε / 2 * v w ^ 2 + M ^ 2 / (2 * ε) - |v w| * M = (ε * |v w| - M) ^ 2 / (2 * ε) := by
        rw [← sq_abs (v w)]; field_simp; ring
      have : 0 ≤ (ε * |v w| - M) ^ 2 / (2 * ε) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hφ (abs_nonneg (v w))]
    · have hv0 := hs w (not_le.1 hw)
      rw [hv0, zero_mul, abs_zero]
      simp only [hG, hv0]
      have : 0 ≤ (Icc (-a) a).indicator (fun _ => M ^ 2 / (2 * ε)) w :=
        Set.indicator_nonneg (fun _ _ => by positivity) w
      nlinarith
  have hle : |cosTransform v τ| ≤ ∫ w, G w := by
    rw [hvhat]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (hint _ (by fun_prop)).abs hGi hpt)
  rw [hGint] at hle
  calc 2 * |cosTransform v τ| ≤ 2 * (ε / 2 * (∫ w, v w ^ 2) + 2 * a * (M ^ 2 / (2 * ε))) := by linarith
    _ = ε * (∫ w, v w ^ 2) + 2 * a * M ^ 2 / ε := by field_simp

/-! ## The archimedean term on the rung -/

lemma kappa_five_vendored : -(249 / 1000 : ℝ) ≤ archKernel 5 := by
  have h := RH.Thesis.CC.Band.kappaq_le 10 (by norm_num)
  have e : (RH.Thesis.CC.Band.kappaq 10 : ℝ) = -249 / 1000 := by
    rw [show RH.Thesis.CC.Band.kappaq 10 = -249 / 1000 from rfl]; push_cast; ring
  rw [e, show ((10 : ℕ) : ℝ) / 2 = 5 by norm_num] at h
  linarith

lemma kappa_thirteen_halves_vendored : 0 ≤ archKernel (13 / 2) := by
  have h := RH.Thesis.CC.Band.kappaq_le 13 (by norm_num)
  have e : (RH.Thesis.CC.Band.kappaq 13 : ℝ) = 14 / 1000 := by
    rw [show RH.Thesis.CC.Band.kappaq 13 = 14 / 1000 from rfl]; push_cast; ring
  rw [e, show ((13 : ℕ) : ℝ) / 2 = 13 / 2 by norm_num] at h
  linarith

/-- **The archimedean term of the deficit from below.** For an even pole-free `v` vanishing outside `|w| ≤ a ≤ 1`:
`∫₀^∞ v̂² sin²(τ log 2) k ≥ −K a⁵ ∫ v²` with `K = 582618627/64000 ≈ 9103.4`. `k` is at least `−5.39` on `[0, 5]`, at least
`k(5) ≥ −0.249` on `[5, 13/2]` and nonnegative beyond, and `v̂` is small on `[0, 13/2]` by `cosTransform_sq_le`. Proof
path: it is the only negative part of the deficit at `q = 2` on the rung. -/
theorem integral_arch_sin_ge_vendored {v : ℝ → ℝ} {a : ℝ} (hc : Continuous v) (hcs : HasCompactSupport v)
    (hs : ∀ u, a < |u| → v u = 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (heven : ∀ w, v (-w) = v w)
    (hm : poleMoment v = 0)
    (hG : IntegrableOn (fun τ => cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ) (Ioi 0)) :
    -(582618627 / 64000 * a ^ 5) * (∫ w, v w ^ 2)
      ≤ ∫ τ in Ioi 0, cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ := by
  have hpt : ∀ τ, ∀ κ B : ℝ, κ ≤ 0 → κ ≤ archKernel τ → cosTransform v τ ^ 2 ≤ B →
      κ * B ≤ cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ := by
    intro τ κ B hκ hk hB
    have hV : 0 ≤ cosTransform v τ ^ 2 := sq_nonneg _
    have hs0 : 0 ≤ Real.sin (τ * L2) ^ 2 := sq_nonneg _
    have hs1 : Real.sin (τ * L2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h1 := mul_nonneg (mul_nonneg hV hs0) (sub_nonneg.2 hk)
    have h2 := mul_nonneg (mul_nonneg hV (sub_nonneg.2 hs1)) (neg_nonneg.2 hκ)
    have h3 := mul_nonneg (sub_nonneg.2 hB) (neg_nonneg.2 hκ)
    nlinarith
  have hk0 : ∀ τ, 0 ≤ τ → -(539 / 100 : ℝ) ≤ archKernel τ := fun τ h => by
    have := RH.Bet.archKernel_ge_zero_val h; norm_num at this ⊢; linarith
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 5 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hG.mono_set Ioc_subset_Ioi_self)
      (hG.mono_set (Ioi_subset_Ioi (by norm_num))),
    ← Ioc_union_Ioi_eq_Ioi (show (5 : ℝ) ≤ 13 / 2 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hG.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
      (hG.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have h1 := setIntegral_ge_of_const_le
    (c := -(539 / 100) * ((2 * a * ((5 ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2) * ∫ w, v w ^ 2))
    measurableSet_Ioc measure_Ioc_lt_top.ne
    (fun τ hτ => hpt τ _ _ (by norm_num) (hk0 τ hτ.1.le)
      (cosTransform_sq_le_vendored hc hcs hs ha0 ha1 heven hm hτ.1.le hτ.2)) (hG.mono_set Ioc_subset_Ioi_self)
  have h2 := setIntegral_ge_of_const_le
    (c := -(249 / 1000) * ((2 * a * (((13 / 2) ^ 2 / 2 + 1 / 4) * a ^ 2) ^ 2) * ∫ w, v w ^ 2))
    (s := Ioc 5 (13 / 2)) measurableSet_Ioc measure_Ioc_lt_top.ne
    (fun τ hτ => hpt τ _ _ (by norm_num)
      (kappa_five_vendored.trans (RH.ArchEnclosure.archKernel_mono (by norm_num) hτ.1.le))
      (cosTransform_sq_le_vendored hc hcs hs ha0 ha1 heven hm (by linarith [hτ.1]) hτ.2))
    (hG.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
  have h3 : 0 ≤ ∫ τ in Ioi (13 / 2 : ℝ), cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => by
      simpa using hpt τ 0 (cosTransform v τ ^ 2) le_rfl
        (kappa_thirteen_halves_vendored.trans (RH.ArchEnclosure.archKernel_mono (by norm_num) (le_of_lt hτ))) le_rfl
  rw [Real.volume_real_Ioc, smul_eq_mul, max_eq_left (by norm_num)] at h1 h2
  nlinarith

/-! ## The prime comb of `T₂ v` on the rung -/

lemma heckeW_two_mul_vendored (v : ℝ → ℝ) (w t : ℝ) :
    RH.NaturalHodge.heckeW 2 v w * RH.NaturalHodge.heckeW 2 v (w + t)
      = 2 * (v (w + L2) * v (w + t + L2) + v (w + L2) * v (w + t - L2)
          + v (w - L2) * v (w + t + L2) + v (w - L2) * v (w + t - L2)) := by
  rw [heckeW_two_apply_vendored, heckeW_two_apply_vendored]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (v (w + L2) + v (w - L2)) * (v (w + t + L2) + v (w + t - L2)) * h

lemma autocorr_heckeW_two_far_vendored {v : ℝ → ℝ} {a : ℝ} (hs : ∀ u, a < |u| → v u = 0) {t : ℝ}
    (h1 : 2 * a < |t|) (h2 : 2 * a < |t - 2 * L2|) (h3 : 2 * a < |t + 2 * L2|) :
    autocorr (RH.NaturalHodge.heckeW 2 v) t = 0 := by
  unfold autocorr
  have : ∀ w, RH.NaturalHodge.heckeW 2 v w * RH.NaturalHodge.heckeW 2 v (w + t) = 0 := fun w => by
    rw [heckeW_two_mul_vendored,
      mul_eq_zero_of_far_vendored hs (r := w + t + L2) (s := w + L2) (by rwa [show w + t + L2 - (w + L2) = t by ring]),
      mul_eq_zero_of_far_vendored hs (r := w + t - L2) (s := w + L2) (by rwa [show w + t - L2 - (w + L2) = t - 2 * L2 by ring]),
      mul_eq_zero_of_far_vendored hs (r := w + t + L2) (s := w - L2) (by rwa [show w + t + L2 - (w - L2) = t + 2 * L2 by ring]),
      mul_eq_zero_of_far_vendored hs (r := w + t - L2) (s := w - L2) (by rwa [show w + t - L2 - (w - L2) = t by ring])]
    ring
  simp [this]

lemma autocorr_heckeW_two_log_four_vendored {v : ℝ → ℝ} {a : ℝ} (hs : ∀ u, a < |u| → v u = 0)
    (h1 : 2 * a < 2 * L2) :
    autocorr (RH.NaturalHodge.heckeW 2 v) (2 * L2) = 2 * ∫ w, v w ^ 2 := by
  have hL : 0 < L2 := Real.log_pos one_lt_two
  unfold autocorr
  have : ∀ w, RH.NaturalHodge.heckeW 2 v w * RH.NaturalHodge.heckeW 2 v (w + 2 * L2) = 2 * v (w + L2) ^ 2 :=
    fun w => by
    rw [heckeW_two_mul_vendored,
      mul_eq_zero_of_far_vendored hs (r := w + 2 * L2 + L2) (s := w + L2)
        (by rw [show w + 2 * L2 + L2 - (w + L2) = 2 * L2 by ring, abs_of_pos (by linarith)]; linarith),
      mul_eq_zero_of_far_vendored hs (r := w + 2 * L2 + L2) (s := w - L2)
        (by rw [show w + 2 * L2 + L2 - (w - L2) = 4 * L2 by ring, abs_of_pos (by linarith)]; linarith),
      mul_eq_zero_of_far_vendored hs (r := w + 2 * L2 - L2) (s := w - L2)
        (by rw [show w + 2 * L2 - L2 - (w - L2) = 2 * L2 by ring, abs_of_pos (by linarith)]; linarith),
      show w + 2 * L2 - L2 = w + L2 by ring]
    ring
  simp_rw [this]
  rw [integral_const_mul, integral_add_right_eq_self (fun w => v w ^ 2) L2]

/-- On the rung `4 < y < 5`, with `v` supported in `|w| ≤ a`, `2a < 2 log 2 − log 3`: the prime comb of `T₂ v` is
`log 2 · ∫ v²`, the prime power `4` alone. Proof path: the positive part of the deficit at `q = 2`. -/
theorem primeComb_heckeW_two_vendored {v : ℝ → ℝ} {a y : ℝ} (hs : ∀ u, a < |u| → v u = 0) (ha0 : 0 ≤ a)
    (hkey : 2 * a < 2 * L2 - Real.log 3) (hl3 : L2 < Real.log 3) (hy4 : 4 ≤ y) (hy5 : y < 5) :
    primeComb y (RH.NaturalHodge.heckeW 2 v) = L2 * ∫ w, v w ^ 2 := by
  have hL : 0 < L2 := Real.log_pos one_lt_two
  have hfl : ⌊y⌋₊ = 4 := (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  unfold primeComb
  rw [hfl, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e2 : autocorr (RH.NaturalHodge.heckeW 2 v) (Real.log ((2 : ℕ) : ℝ)) = 0 := by
    push_cast
    refine autocorr_heckeW_two_far_vendored hs ?_ ?_ ?_
    · rw [abs_of_pos hL]; linarith
    · rw [show L2 - 2 * L2 = -L2 by ring, abs_neg, abs_of_pos hL]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have e3 : autocorr (RH.NaturalHodge.heckeW 2 v) (Real.log ((3 : ℕ) : ℝ)) = 0 := by
    push_cast
    refine autocorr_heckeW_two_far_vendored hs ?_ ?_ ?_
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have e4 : autocorr (RH.NaturalHodge.heckeW 2 v) (Real.log ((4 : ℕ) : ℝ)) = 2 * ∫ w, v w ^ 2 := by
    push_cast
    rw [log_four_vendored]
    exact autocorr_heckeW_two_log_four_vendored hs (by linarith)
  have hΛ4 : Λ 4 = L2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  rw [e2, e3, e4, hΛ4, show Real.sqrt ((4 : ℕ) : ℝ) = 2 by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp
  ring

/-! ## The deficit on the rung `4 < y < 5` -/

/-- The support facts on the rung: `v` vanishes outside `|w| ≤ a`, `a = log y / 2 − log 2`, with `0 ≤ a ≤ 1/8` and
`2a < 2 log 2 − log 3`. -/
lemma rung_facts_vendored {y : ℝ} (hy4 : 4 < y) (hy5 : y < 5) :
    0 ≤ Real.log y / 2 - L2 ∧ Real.log y / 2 - L2 ≤ 1 / 8 ∧
      2 * (Real.log y / 2 - L2) < 2 * L2 - Real.log 3 ∧ L2 < Real.log 3 := by
  have hy0 : 0 < y := by linarith
  have h4 : 2 * L2 < Real.log y := log_four_vendored ▸ Real.log_lt_log (by norm_num) hy4
  have hdiv : Real.log (y / 4) = Real.log y - 2 * L2 := by
    rw [Real.log_div hy0.ne' (by norm_num), log_four_vendored]
  have hle := Real.log_le_sub_one_of_pos (show 0 < y / 4 by positivity)
  have h16 : Real.log (3 * y) < Real.log 16 := Real.log_lt_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) hy0.ne', show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h16
  push_cast at h16
  have hl3 : L2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, hl3⟩

/-- **The deficit at `q = 2` on the rung `4 < y < 5`.** On the side conditions,
`zetaDeficit 2 y v = (8/π) ∫₀^∞ v̂(τ)² sin²(τ log 2) k(τ) dτ + 2 log 2 · ∫ v²`: the pole terms vanish, `v` meets no prime
power and `T₂ v` meets only `4`, and `T̂₂ v = 2√2 cos(τ log 2) v̂`. Proof path: the deficit that `RamanujanAt 2` asks to be
nonnegative, in closed form on the first rung. -/
theorem zetaDeficit_two_eq {y : ℝ} (hy4 : 4 < y) (hy5 : y < 5) {v : ℝ → ℝ} (h : Side 2 y v) :
    zetaDeficit 2 y v
      = 8 / Real.pi * (∫ τ in Ioi 0, cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ)
        + 2 * L2 * ∫ w, v w ^ 2 := by
  obtain ⟨-, hv, hTv, hm⟩ := h
  obtain ⟨ha0, ha8, hkey, hl3⟩ := rung_facts_vendored hy4 hy5
  have hL : 0 < L2 := Real.log_pos one_lt_two
  have hs := support_of_side_vendored hv hTv
  have hc := hv.smooth.continuous
  have hcs := RH.Plans.FillM3M7.win_cs hv
  have hT : ∀ τ, cosTransform (RH.NaturalHodge.heckeW 2 v) τ
      = 2 * Real.sqrt 2 * Real.cos (τ * L2) * cosTransform v τ := fun τ => by
    simpa using RH.Plans.FillM3M7.cosTransform_heckeW hc hcs 2 τ
  have hIv := RH.Bet.integrableOn_sq_arch hv
  have hIT := RH.Bet.integrableOn_sq_arch hTv
  have hpt : ∀ τ, cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ
      = cosTransform v τ ^ 2 * archKernel τ
        - 1 / 8 * (cosTransform (RH.NaturalHodge.heckeW 2 v) τ ^ 2 * archKernel τ) := fun τ => by
    rw [hT]
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h2 := Real.cos_sq_add_sin_sq (τ * L2)
    linear_combination (cosTransform v τ ^ 2 * archKernel τ) * h2
      + (cosTransform v τ ^ 2 * archKernel τ * Real.cos (τ * L2) ^ 2 / 2) * h1
  have hTpt : ∀ τ, cosTransform (RH.NaturalHodge.heckeW 2 v) τ ^ 2 * archKernel τ
      = 8 * (cosTransform v τ ^ 2 * archKernel τ)
        - 8 * (cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ) := fun τ => by
    rw [hpt]; ring
  have hG : IntegrableOn (fun τ => cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ) (Ioi 0) := by
    have := hIv.sub (hIT.const_mul (1 / 8))
    exact this.congr_fun (fun τ _ => (hpt τ).symm) measurableSet_Ioi
  have hIT' : ∫ τ in Ioi 0, cosTransform (RH.NaturalHodge.heckeW 2 v) τ ^ 2 * archKernel τ
      = 8 * (∫ τ in Ioi 0, cosTransform v τ ^ 2 * archKernel τ)
        - 8 * ∫ τ in Ioi 0, cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ := by
    simp_rw [hTpt]
    rw [integral_sub (hIv.const_mul 8) (hG.const_mul 8), integral_const_mul, integral_const_mul]
  have hPT : poleMoment (RH.NaturalHodge.heckeW 2 v) = 0 := by
    rw [RH.NaturalHodge.poleMoment_heckeW 2 (by norm_num) hv, hm, mul_zero]
  unfold zetaDeficit weilForm
  rw [hm, hPT, hIT', primeComb_eq_zero_vendored hs (by linarith) y, primeComb_heckeW_two_vendored hs ha0 hkey hl3 hy4.le hy5]
  push_cast
  ring

/-- **The first rung of `RamanujanAt 2`, level `4 < y < 5`.** On the side conditions at `q = 2`,
`½ ∫ v² ≤ zetaDeficit 2 y v`. The prime power `4` pays `2 log 2 · ∫ v² ≥ 1.386 ∫ v²`; the archimedean term costs at most
`(8/π) · 9103.4 · a⁵ · ∫ v² ≤ 0.741 ∫ v²` since `a ≤ 1/8`. Proof path: the one-prime door's inequality at `q = 2`, proved
on the levels below the prime `5`. -/
theorem zetaDeficit_two_ge {y : ℝ} (hy4 : 4 < y) (hy5 : y < 5) {v : ℝ → ℝ} (h : Side 2 y v) :
    1 / 2 * ∫ w, v w ^ 2 ≤ zetaDeficit 2 y v := by
  rw [zetaDeficit_two_eq hy4 hy5 h]
  obtain ⟨-, hv, hTv, hm⟩ := h
  obtain ⟨ha0, ha8, -, -⟩ := rung_facts_vendored hy4 hy5
  have hs := support_of_side_vendored hv hTv
  have hc := hv.smooth.continuous
  have hcs := RH.Plans.FillM3M7.win_cs hv
  have hIv := RH.Bet.integrableOn_sq_arch hv
  have hIT := RH.Bet.integrableOn_sq_arch hTv
  have hG : IntegrableOn (fun τ => cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ) (Ioi 0) := by
    have hT : ∀ τ, cosTransform (RH.NaturalHodge.heckeW 2 v) τ
        = 2 * Real.sqrt 2 * Real.cos (τ * L2) * cosTransform v τ := fun τ => by
      simpa using RH.Plans.FillM3M7.cosTransform_heckeW hc hcs 2 τ
    refine (hIv.sub (hIT.const_mul (1 / 8))).congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hT]
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h2 := Real.cos_sq_add_sin_sq (τ * L2)
    linear_combination (-(cosTransform v τ ^ 2 * archKernel τ)) * h2
      + (-(cosTransform v τ ^ 2 * archKernel τ * Real.cos (τ * L2) ^ 2 / 2)) * h1
  have hA := integral_arch_sin_ge_vendored hc hcs hs ha0 (by linarith) hv.even hm hG
  set E := ∫ w, v w ^ 2
  set I := ∫ τ in Ioi 0, cosTransform v τ ^ 2 * Real.sin (τ * L2) ^ 2 * archKernel τ
  have hE : 0 ≤ E := integral_nonneg fun w => sq_nonneg _
  have ha5 : (Real.log y / 2 - L2) ^ 5 ≤ (1 / 8) ^ 5 := pow_le_pow_left₀ ha0 ha8 5
  have hI : -(582618627 / 64000 * (1 / 8) ^ 5) * E ≤ I := by
    have := mul_le_mul_of_nonneg_right ha5 hE
    nlinarith
  have hπ := Real.pi_gt_three
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hl2 := Real.log_two_gt_d9
  have h8 : -(8 / 3 * (582618627 / 64000 * (1 / 8) ^ 5) * E) ≤ 8 / Real.pi * I := by
    have hq : 8 / Real.pi ≤ 8 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ.le
    have hq0 : 0 ≤ 8 / Real.pi := by positivity
    have hc0 : 0 ≤ 582618627 / 64000 * (1 / 8 : ℝ) ^ 5 * E := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hI hq0, mul_le_mul_of_nonneg_right hq hc0]
  norm_num at h8 hl2 ⊢
  nlinarith

/-! ## The rung below level `5` -/

/-- **`RamanujanAt 2` below level `5`.** For `1 < y < 5` the deficit at `q = 2` is nonnegative on the side conditions:
`0` up to level `4`, at least `½ ∫ v²` above. Proof path: the first rung of the one-prime door's input at `q = 2`. -/
theorem zetaDeficit_two_nonneg_of_lt_five {y : ℝ} (hy5 : y < 5) {v : ℝ → ℝ} (h : Side 2 y v) :
    0 ≤ zetaDeficit 2 y v := by
  rcases le_or_gt y 4 with hy4 | hy4
  · exact (zetaDeficit_two_eq_zero_of_le_four hy4 h).ge
  · have hE : 0 ≤ ∫ w, v w ^ 2 := integral_nonneg fun w => sq_nonneg (v w)
    have := zetaDeficit_two_ge hy4 hy5 h
    linarith

/-- **`RamanujanAt 2` restricted to levels below `5`**, in the shape of `RamanujanAt`: `W(T₂ v) ≤ 8 W(v)` for every
pole-free window `v` of level `1 < y < 5` whose Hecke image is a window of that level. Proof path: the one-prime door's
hypothesis at `q = 2` on its first rung. -/
theorem ramanujanAt_two_of_lt_five_vendored :
    ∀ y : ℝ, 1 < y → y < 5 → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW 2 v) →
      poleMoment v = 0 → weilForm y (RH.NaturalHodge.heckeW 2 v) ≤ 4 * (2 : ℕ) * weilForm y v := by
  intro y hy hy5 v hv hTv hm
  have := zetaDeficit_two_nonneg_of_lt_five hy5 ⟨hy, hv, hTv, hm⟩
  unfold zetaDeficit at this
  linarith

/-! ## The φ⁴ lower form on the rung -/

/-- On the side conditions at `q = 2` at a level `1 < y < 16`, every window-weighted prime coefficient of `v` is `0`:
`v` vanishes at `log m` for `m ≥ 2`, and `Λ(0) = Λ(1) = 0`. Proof path: the witness matrix of the φ⁴ form is `0` on the
first rung. -/
theorem cCoef_eq_zero_first_rung_vendored {y : ℝ} (hy16 : y < 16) {v : ℝ → ℝ} (h : Side 2 y v) (m : ℕ) :
    cCoef v m = 0 := by
  obtain ⟨hy, hv, hTv, -⟩ := h
  unfold cCoef
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp
  · have hL : 0 < L2 := Real.log_pos one_lt_two
    have hly : Real.log y < 4 * L2 := by
      have := Real.log_lt_log (by linarith) hy16
      rwa [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
    have hlm : L2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    rw [support_of_side_vendored hv hTv _ (by rw [abs_of_pos (by linarith)]; linarith), mul_zero]

theorem Zmat_eq_zero_first_rung (bl : BrandtLevel) (x : ℝ) {y : ℝ} (hy16 : y < 16) {v : ℝ → ℝ}
    (h : Side 2 y v) : Zmat bl x v = 0 := by
  unfold Zmat
  simp [cCoef_eq_zero_first_rung_vendored hy16 h]

/-- **The φ⁴ lower form vanishes on the first rung.** On the side conditions at `q = 2` at a level `y < 16`, with the
witness window `g = v`, at every Brandt level and every cut-off `x`: `phi4Lower bl x v = 0` (the witness matrix and the
photon normalisation are `0`). Proof path: the latch's lower-bound form on the rung where the deficit is proved. -/
theorem phi4Lower_eq_zero_first_rung_vendored (bl : BrandtLevel) (x : ℝ) {y : ℝ} (hy16 : y < 16) {v : ℝ → ℝ}
    (h : Side 2 y v) : phi4Lower bl x v = 0 := by
  have hZ := Zmat_eq_zero_first_rung bl x hy16 h
  have he : eCoef bl x v = 0 := by
    unfold eCoef; simp [cCoef_eq_zero_first_rung_vendored hy16 h]
  unfold phi4Lower QE G
  rw [hZ, he]
  simp

/-- **The lower-bound door's inequality on the first rung**: for `y < 5` on the side conditions at `q = 2`,
`phi4Lower bl x v ≤ zetaDeficit 2 y v` at every Brandt level and cut-off. Proof path: the inequality `hlow` of
`riemannHypothesis_of_phi4_lower` at `q = 2`, with the witness window `v`, on the levels below `5`. -/
theorem phi4Lower_le_zetaDeficit_first_rung (bl : BrandtLevel) (x : ℝ) {y : ℝ} (hy5 : y < 5) {v : ℝ → ℝ}
    (h : Side 2 y v) : phi4Lower bl x v ≤ zetaDeficit 2 y v := by
  rw [phi4Lower_eq_zero_first_rung_vendored bl x (by linarith) h]
  exact zetaDeficit_two_nonneg_of_lt_five hy5 h

end RH.LatchClose.FirstRung

#print axioms RH.LatchClose.FirstRung.zetaDeficit_two_eq_zero_of_le_four
#print axioms RH.LatchClose.FirstRung.zetaDeficit_two_eq
#print axioms RH.LatchClose.FirstRung.zetaDeficit_two_ge
#print axioms RH.LatchClose.FirstRung.zetaDeficit_two_nonneg_of_lt_five
#print axioms RH.LatchClose.FirstRung.ramanujanAt_two_of_lt_five_vendored
#print axioms RH.LatchClose.FirstRung.cCoef_eq_zero_first_rung_vendored
#print axioms RH.LatchClose.FirstRung.phi4Lower_eq_zero_first_rung_vendored
#print axioms RH.LatchClose.FirstRung.phi4Lower_le_zetaDeficit_first_rung
