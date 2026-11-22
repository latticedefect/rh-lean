import Mathlib
import Definitions.Def_U63_LevinsonStep
import Theorems.Thm_RH_LevinsonStep_cosTransform_shift
import Theorems.Thm_RH_LevinsonStep_sinTransform_shift
import Theorems.Thm_RH_LevinsonStep_IsBump_integrable_mul
import Theorems.Thm_RH_LevinsonStep_IsBump_shift
import Theorems.Thm_RH_LevinsonStep_IsBump_arch_integrable
import Theorems.Thm_RH_LevinsonStep_IsBump_combS_eq_sum
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_abs_archKernel_sub_log_le

open MeasureTheory Filter Topology Set
open RH.Thesis RH.LevinsonStep RH.OddPrimeTwo

namespace RH.LevinsonReflection

/-- An integral of a function vanishing outside `[a, b]` and bounded by `c` on it is at most `c (b − a)`. -/
theorem abs_integral_le_of_supp {h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hs : ∀ w, w < a ∨ b < w → h w = 0) (hb : ∀ w ∈ Icc a b, |h w| ≤ c) :
    |∫ w, h w| ≤ c * (b - a) := by
  have e : ∫ w in Icc a b, h w = ∫ w, h w := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    apply hs
    simp only [mem_Icc, not_and_or, not_le] at hw
    exact hw
  rw [← e]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b) (f := h) (C := c)
    measure_Icc_lt_top (fun w hw => by simpa [Real.norm_eq_abs] using hb w hw)
  rw [Real.norm_eq_abs] at this
  simpa [Real.volume_real_Icc_of_le hab] using this

/-- `log v ≤ 2 √v` for `v > 0`. -/
theorem log_le_two_sqrt {v : ℝ} (hv : 0 < v) : Real.log v ≤ 2 * Real.sqrt v := by
  have h1 : Real.log (Real.sqrt v) ≤ Real.sqrt v - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hv)
  rw [Real.log_sqrt hv.le] at h1
  linarith

/-- The archimedean kernel grows at most like `2 √(1 + τ)`. -/
theorem abs_archKernel_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |archKernel τ| ≤ (|archKernel 0| + |archKernel 3| + 12) + 2 * Real.sqrt (1 + τ) := by
  have hs : 0 ≤ Real.sqrt (1 + τ) := Real.sqrt_nonneg _
  rcases le_or_gt τ 3 with h3 | h3
  · have l := RH.Thesis.Golden.archKernel_mono le_rfl hτ
    have r := RH.Thesis.Golden.archKernel_mono hτ h3
    rw [abs_le]
    constructor
    · have := neg_abs_le (archKernel 0); have := abs_nonneg (archKernel 3); linarith
    · have := le_abs_self (archKernel 3); have := abs_nonneg (archKernel 0); linarith
  · have hk := RH.Plans.DigammaFix.ArchLogSharp.abs_archKernel_sub_log_le h3.le
    have hτ0 : 0 < τ := by linarith
    have hpi : 0 < 2 * Real.pi := by positivity
    have hlog : Real.log (τ / (2 * Real.pi)) = Real.log τ - Real.log (2 * Real.pi) :=
      Real.log_div hτ0.ne' hpi.ne'
    have l1 : 0 ≤ Real.log τ := Real.log_nonneg (by linarith)
    have l2 : Real.log τ ≤ Real.log (1 + τ) := Real.log_le_log hτ0 (by linarith)
    have l3 := log_le_two_sqrt (show 0 < 1 + τ by linarith)
    have l4 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have l5 : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 := Real.log_le_sub_one_of_pos hpi
    have l6 : 17 / τ ≤ 6 := by rw [div_le_iff₀ hτ0]; linarith
    have := abs_nonneg (archKernel 0); have := abs_nonneg (archKernel 3)
    rw [hlog] at hk
    rw [abs_le] at hk ⊢
    constructor <;> nlinarith [Real.pi_lt_d2]

/-- Half-period shift: for a bump and `τ > 0`, `2 C_u(τ) = ∫ (u(w) − u(w + π/τ)) cos τw`. -/
theorem two_cosTransform_eq {u : ℝ → ℝ} {a b : ℝ} (hu : IsBump a b u) {τ : ℝ} (hτ : 0 < τ) :
    2 * cosTransform u τ = ∫ w, (u w - u (w + Real.pi / τ)) * Real.cos (τ * w) := by
  have hs := cosTransform_shift hu (-(Real.pi / τ)) τ
  have e1 : τ * -(Real.pi / τ) = -Real.pi := by field_simp
  rw [e1, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi] at hs
  have e2 : cosTransform (shift (-(Real.pi / τ)) u) τ = ∫ w, u (w + Real.pi / τ) * Real.cos (τ * w) := by
    unfold cosTransform shift
    congr 1; funext w; congr 2; ring
  have i1 := hu.integrable_mul (φ := fun w => Real.cos (τ * w)) (by fun_prop)
  have i2 := (hu.shift (-(Real.pi / τ))).integrable_mul (φ := fun w => Real.cos (τ * w)) (by fun_prop)
  have e3 : (fun w => shift (-(Real.pi / τ)) u w * Real.cos (τ * w))
      = fun w => u (w + Real.pi / τ) * Real.cos (τ * w) := by
    funext w; unfold shift; congr 2; ring
  rw [e3] at i2
  have e4 : (fun w => (u w - u (w + Real.pi / τ)) * Real.cos (τ * w))
      = fun w => u w * Real.cos (τ * w) - u (w + Real.pi / τ) * Real.cos (τ * w) := by funext w; ring
  rw [e4, integral_sub i1 i2, ← e2]
  unfold cosTransform at hs ⊢
  linarith

theorem two_sinTransform_eq {u : ℝ → ℝ} {a b : ℝ} (hu : IsBump a b u) {τ : ℝ} (hτ : 0 < τ) :
    2 * sinTransform u τ = ∫ w, (u w - u (w + Real.pi / τ)) * Real.sin (τ * w) := by
  have hs := sinTransform_shift hu (-(Real.pi / τ)) τ
  have e1 : τ * -(Real.pi / τ) = -Real.pi := by field_simp
  rw [e1, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi] at hs
  have e2 : sinTransform (shift (-(Real.pi / τ)) u) τ = ∫ w, u (w + Real.pi / τ) * Real.sin (τ * w) := by
    unfold sinTransform shift
    congr 1; funext w; congr 2; ring
  have i1 := hu.integrable_mul (φ := fun w => Real.sin (τ * w)) (by fun_prop)
  have i2 := (hu.shift (-(Real.pi / τ))).integrable_mul (φ := fun w => Real.sin (τ * w)) (by fun_prop)
  have e3 : (fun w => shift (-(Real.pi / τ)) u w * Real.sin (τ * w))
      = fun w => u (w + Real.pi / τ) * Real.sin (τ * w) := by
    funext w; unfold shift; congr 2; ring
  rw [e3] at i2
  have e4 : (fun w => (u w - u (w + Real.pi / τ)) * Real.sin (τ * w))
      = fun w => u w * Real.sin (τ * w) - u (w + Real.pi / τ) * Real.sin (τ * w) := by funext w; ring
  rw [e4, integral_sub i1 i2, ← e2]
  unfold sinTransform at hs ⊢
  linarith

/-- The decay of a transform of a bounded Lipschitz bump of `[0, R]`, from the two bounds `∫|u|` and the half-period
shift. `T` is the cosine or the sine. -/
theorem abs_transform_le {u : ℝ → ℝ} {R M Λ : ℝ} (hR : 0 ≤ R) (hu : IsBump 0 R u) (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ)
    (hM : ∀ w, |u w| ≤ M) (hΛ : ∀ w w', |u w - u w'| ≤ Λ * |w - w'|) {T : ℝ → ℝ} (hT : ∀ x, |T x| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) {I : ℝ} (hI : I = ∫ w, u w * T (τ * w))
    (h2 : 2 * I = ∫ w, (u w - u (w + Real.pi / τ)) * T (τ * w)) :
    |I| ≤ (2 * R * M + Λ * Real.pi * (R + Real.pi)) / (1 + τ) := by
  have hpos : 0 < 1 + τ := by linarith
  rw [le_div_iff₀ hpos]
  have hA : 0 ≤ Λ * Real.pi * (R + Real.pi) := by positivity
  rcases le_or_gt τ 1 with h1 | h1
  · have hb : |I| ≤ M * (R - 0) := by
      rw [hI]
      apply abs_integral_le_of_supp hR
      · intro w hw; rw [hu.support w hw, zero_mul]
      · intro w _; rw [abs_mul]
        exact (mul_le_mul (hM w) (hT _) (abs_nonneg _) hM0).trans_eq (mul_one M)
    have := abs_nonneg I
    nlinarith
  · set h := Real.pi / τ with hh
    have hh0 : 0 < h := by positivity
    have hhpi : h ≤ Real.pi := by rw [hh, div_le_iff₀ hτ]; nlinarith [Real.pi_pos]
    have hb : |2 * I| ≤ (Λ * h) * (R - -h) := by
      rw [h2]
      apply abs_integral_le_of_supp (by linarith)
      · intro w hw
        rcases hw with hw | hw
        · rw [hu.support w (Or.inl (by linarith)), hu.support (w + h) (Or.inl (by linarith))]; ring
        · rw [hu.support w (Or.inr hw), hu.support (w + h) (Or.inr (by linarith))]; ring
      · intro w _
        rw [abs_mul]
        have := hΛ w (w + h)
        rw [show w - (w + h) = -h by ring, abs_neg, abs_of_pos hh0] at this
        exact (mul_le_mul this (hT _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    rw [abs_mul, abs_two] at hb
    have key : Λ * h * τ = Λ * Real.pi := by rw [hh]; field_simp
    have hRh : R - -h ≤ R + Real.pi := by linarith
    have : |I| * (2 * τ) ≤ Λ * Real.pi * (R + Real.pi) := by
      have := mul_le_mul_of_nonneg_right hb hτ.le
      calc |I| * (2 * τ) = 2 * |I| * τ := by ring
        _ ≤ Λ * h * (R - -h) * τ := this
        _ = Λ * Real.pi * (R - -h) := by rw [mul_right_comm, key]
        _ ≤ Λ * Real.pi * (R + Real.pi) := by
            apply mul_le_mul_of_nonneg_left hRh; positivity
    have := abs_nonneg I
    have : 0 ≤ 2 * R * M := by positivity
    nlinarith

theorem abs_cosTransform_le {u : ℝ → ℝ} {R M Λ : ℝ} (hR : 0 ≤ R) (hu : IsBump 0 R u) (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ)
    (hM : ∀ w, |u w| ≤ M) (hΛ : ∀ w w', |u w - u w'| ≤ Λ * |w - w'|) {τ : ℝ} (hτ : 0 < τ) :
    |cosTransform u τ| ≤ (2 * R * M + Λ * Real.pi * (R + Real.pi)) / (1 + τ) :=
  abs_transform_le hR hu hM0 hΛ0 hM hΛ (T := Real.cos) Real.abs_cos_le_one hτ rfl (two_cosTransform_eq hu hτ)

theorem abs_sinTransform_le {u : ℝ → ℝ} {R M Λ : ℝ} (hR : 0 ≤ R) (hu : IsBump 0 R u) (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ)
    (hM : ∀ w, |u w| ≤ M) (hΛ : ∀ w w', |u w - u w'| ≤ Λ * |w - w'|) {τ : ℝ} (hτ : 0 < τ) :
    |sinTransform u τ| ≤ (2 * R * M + Λ * Real.pi * (R + Real.pi)) / (1 + τ) :=
  abs_transform_le hR hu hM0 hΛ0 hM hΛ (T := Real.sin) Real.abs_sin_le_one hτ rfl (two_sinTransform_eq hu hτ)

/-! ### Continuity of the stationary form along a uniformly close, uniformly Lipschitz sequence -/

theorem abs_integral_sub_le {f g ψ : ℝ → ℝ} {R ε B : ℝ} (hR : 0 ≤ R) (hf : IsBump 0 R f) (hg : IsBump 0 R g)
    (hψ : Continuous ψ) (hB0 : 0 ≤ B) (hB : ∀ w ∈ Icc 0 R, |ψ w| ≤ B) (hε : ∀ w, |f w - g w| ≤ ε) :
    |(∫ w, f w * ψ w) - ∫ w, g w * ψ w| ≤ ε * B * R := by
  rw [← integral_sub (hf.integrable_mul hψ) (hg.integrable_mul hψ)]
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have := abs_integral_le_of_supp (h := fun w => f w * ψ w - g w * ψ w) (c := ε * B) hR
    (fun w hw => by rw [hf.support w hw, hg.support w hw]; ring)
    (fun w hw => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hε w) (hB w hw) (abs_nonneg _) hε0)
  simpa using this

theorem tendsto_of_abs_sub_le {a : ℕ → ℝ} {A C : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, |a n - A| ≤ C * ε n) : Tendsto a atTop (𝓝 A) := by
  have hC : Tendsto (fun n => C * ε n) atTop (𝓝 0) := by simpa using hε.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using h n) hC

theorem rpow_neg_three_halves {v : ℝ} (hv : 0 < v) : v ^ (-(3 / 2 : ℝ)) = Real.sqrt v / v ^ 2 := by
  rw [Real.rpow_neg hv.le, show (3 / 2 : ℝ) = 2 - 1 / 2 by norm_num, Real.rpow_sub hv, Real.sqrt_eq_rpow]
  norm_num

/-- The pointwise bound that dominates the archimedean integrand. -/
theorem arch_integrand_le {C S k E K τ : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K) (hC : |C| ≤ E / (1 + τ))
    (hS : |S| ≤ E / (1 + τ)) (hk : |k| ≤ K + 2 * Real.sqrt (1 + τ)) :
    |(C ^ 2 + S ^ 2) * k| ≤ 2 * E ^ 2 * (K + 2) * (1 + τ) ^ (-(3 / 2 : ℝ)) := by
  have hv : 0 < 1 + τ := by linarith
  rw [rpow_neg_three_halves hv]
  set v := 1 + τ with hvdef
  have hs1 : 1 ≤ Real.sqrt v := Real.one_le_sqrt.2 (by linarith)
  have hC2 : C ^ 2 ≤ (E / v) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hC 2
  have hS2 : S ^ 2 ≤ (E / v) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  have hk' : |k| ≤ (K + 2) * Real.sqrt v := by nlinarith
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ C ^ 2 + S ^ 2)]
  have h1 : (C ^ 2 + S ^ 2) * |k| ≤ (2 * (E / v) ^ 2) * ((K + 2) * Real.sqrt v) :=
    mul_le_mul (by linarith) hk' (abs_nonneg _) (by positivity)
  calc (C ^ 2 + S ^ 2) * |k| ≤ (2 * (E / v) ^ 2) * ((K + 2) * Real.sqrt v) := h1
    _ = 2 * E ^ 2 * (K + 2) * (Real.sqrt v / v ^ 2) := by field_simp

theorem tendsto_cosTransform {R : ℝ} (hR : 0 ≤ R) {u : ℝ → ℝ} (hu : IsBump 0 R u) {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, IsBump 0 R (f n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hclose : ∀ n w, |f n w - u w| ≤ ε n)
    (τ : ℝ) : Tendsto (fun n => cosTransform (f n) τ) atTop (𝓝 (cosTransform u τ)) := by
  apply tendsto_of_abs_sub_le hε (C := 1 * R)
  intro n
  have := abs_integral_sub_le (ψ := fun w => Real.cos (τ * w)) hR (hf n) hu (by fun_prop) zero_le_one
    (fun w _ => Real.abs_cos_le_one _) (hclose n)
  unfold cosTransform; linarith

theorem tendsto_sinTransform {R : ℝ} (hR : 0 ≤ R) {u : ℝ → ℝ} (hu : IsBump 0 R u) {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, IsBump 0 R (f n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hclose : ∀ n w, |f n w - u w| ≤ ε n)
    (τ : ℝ) : Tendsto (fun n => sinTransform (f n) τ) atTop (𝓝 (sinTransform u τ)) := by
  apply tendsto_of_abs_sub_le hε (C := 1 * R)
  intro n
  have := abs_integral_sub_le (ψ := fun w => Real.sin (τ * w)) hR (hf n) hu (by fun_prop) zero_le_one
    (fun w _ => Real.abs_sin_le_one _) (hclose n)
  unfold sinTransform; linarith

theorem tendsto_autocorr {R M : ℝ} (hR : 0 ≤ R) {u : ℝ → ℝ} (hu : IsBump 0 R u) {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, IsBump 0 R (f n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hclose : ∀ n w, |f n w - u w| ≤ ε n)
    (hM0 : 0 ≤ M) (hM : ∀ n w, |f n w| ≤ M) (hMu : ∀ w, |u w| ≤ M) (t : ℝ) :
    Tendsto (fun n => autocorr (f n) t) atTop (𝓝 (autocorr u t)) := by
  apply tendsto_of_abs_sub_le hε (C := 2 * M * R)
  intro n
  have hε0 : 0 ≤ ε n := (abs_nonneg _).trans (hclose n 0)
  unfold autocorr
  rw [← integral_sub ((hf n).integrable_mul (φ := fun w => f n (w + t)) ((hf n).smooth.continuous.comp (by fun_prop)))
    (hu.integrable_mul (φ := fun w => u (w + t)) (hu.smooth.continuous.comp (by fun_prop)))]
  have := abs_integral_le_of_supp (h := fun w => f n w * f n (w + t) - u w * u (w + t)) (c := 2 * M * ε n) hR
    (fun w hw => by rw [(hf n).support w hw, hu.support w hw]; ring)
    (fun w _ => by
      have e : f n w * f n (w + t) - u w * u (w + t)
          = f n w * (f n (w + t) - u (w + t)) + (f n w - u w) * u (w + t) := by ring
      rw [e]
      calc |f n w * (f n (w + t) - u (w + t)) + (f n w - u w) * u (w + t)|
          ≤ |f n w| * |f n (w + t) - u (w + t)| + |f n w - u w| * |u (w + t)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ M * ε n + ε n * M := by
            gcongr
            · exact hM n w
            · exact hclose n _
            · exact hclose n w
            · exact hMu _
        _ = 2 * M * ε n := by ring)
  simp only [sub_zero] at this
  linarith

/-- **The stationary form is continuous along uniformly close, uniformly bounded, uniformly Lipschitz bumps of one
interval.** The pole terms and the comb pass through the uniform convergence on the interval; the archimedean integral by
dominated convergence, the transforms decaying like `1/(1 + τ)` uniformly (half-period shift) and the kernel growing at
most like `√τ`. On the proof path it carries a negative form from a bump to its approximants in a translate span. -/
theorem weilS_tendsto {R M Λ : ℝ} (hR : 0 ≤ R) {u : ℝ → ℝ} (hu : IsBump 0 R u)
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, IsBump 0 R (f n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n w, |f n w - u w| ≤ ε n) (hM0 : 0 ≤ M) (hM : ∀ n w, |f n w| ≤ M) (hMu : ∀ w, |u w| ≤ M)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ n w w', |f n w - f n w'| ≤ Λ * |w - w'|) :
    Tendsto (fun n => weilS (f n)) atTop (𝓝 (weilS u)) := by
  -- pole terms
  have hP : Tendsto (fun n => poleP (f n)) atTop (𝓝 (poleP u)) := by
    apply tendsto_of_abs_sub_le hε (C := Real.exp (R / 2) * R)
    intro n
    have := abs_integral_sub_le (ψ := fun w => Real.exp (w / 2)) (B := Real.exp (R / 2)) hR (hf n) hu (by fun_prop) (Real.exp_pos _).le
      (fun w hw => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (by linarith [hw.2])) (hclose n)
    unfold poleP; linarith
  have hPM : Tendsto (fun n => poleMoment (f n)) atTop (𝓝 (poleMoment u)) := by
    apply tendsto_of_abs_sub_le hε (C := 1 * R)
    intro n
    have := abs_integral_sub_le (ψ := fun w => Real.exp (-w / 2)) hR (hf n) hu (by fun_prop) zero_le_one
      (fun w hw => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by linarith [hw.1])) (hclose n)
    unfold poleMoment; linarith
  -- the comb, a finite sum on one interval
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (R - 0))
  have hcomb : Tendsto (fun n => combS (f n)) atTop (𝓝 (combS u)) := by
    rw [hu.combS_eq_sum hN]
    have e : (fun n => combS (f n))
        = fun n => ∑ m ∈ Finset.range N, Λ m / Real.sqrt (m : ℝ) * autocorr (f n) (Real.log (m : ℝ)) := by
      funext n; exact (hf n).combS_eq_sum hN
    rw [e]
    exact tendsto_finsetSum _ (fun m _ =>
      (tendsto_autocorr hR hu hf hε hclose hM0 hM hMu _).const_mul _)
  -- the archimedean integral
  set E := 2 * R * M + Λ * Real.pi * (R + Real.pi)
  set K := |archKernel 0| + |archKernel 3| + 12
  have hK : 0 ≤ K := by positivity
  have harch : Tendsto (fun n => ∫ τ in Ioi (0 : ℝ), (cosTransform (f n) τ ^ 2 + sinTransform (f n) τ ^ 2)
      * archKernel τ) atTop (𝓝 (∫ τ in Ioi (0 : ℝ), (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ)) := by
    apply tendsto_integral_of_dominated_convergence (fun τ => 2 * E ^ 2 * (K + 2) * (1 + ‖τ‖) ^ (-(3 / 2 : ℝ)))
    · intro n; exact ((hf n).arch_integrable).aestronglyMeasurable
    · exact ((integrable_one_add_norm (μ := volume) (E := ℝ) (r := 3 / 2) (by norm_num)).const_mul _).integrableOn
    · intro n
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun τ hτ => ?_)
      have hτ0 : 0 < τ := hτ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ0]
      exact arch_integrand_le hτ0 hK (abs_cosTransform_le hR (hf n) hM0 hΛ0 (hM n) (hΛ n) hτ0)
        (abs_sinTransform_le hR (hf n) hM0 hΛ0 (hM n) (hΛ n) hτ0) (abs_archKernel_le hτ0.le)
    · exact Eventually.of_forall (fun τ =>
        (((tendsto_cosTransform hR hu hf hε hclose τ).pow 2).add
          ((tendsto_sinTransform hR hu hf hε hclose τ).pow 2)).mul_const _)
  unfold weilS
  exact (((hP.mul hPM).const_mul 2).add (harch.const_mul (1 / Real.pi))).sub (hcomb.const_mul 2)

end RH.LevinsonReflection
