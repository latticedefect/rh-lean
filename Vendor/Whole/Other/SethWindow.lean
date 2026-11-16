-- VENDORED from intake/raw/lattice_collab/pin/SethWindow.lean@a4423562 (whole file, sealed as it is; source sha256 580e0fc79bac7c3c68f22950738c6eab95375a148ee1939428450cc5a58e2daf): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own test (2026-11-08; Tom: "stop lets bring in his window and see"). Seth Schultz's gate read by our Weil form.
-- His two definitions are copied verbatim from seth-schultz/lattice-collab @ bf2ab0ad7704b62da3f9610159157b12a8c3886e:
-- `DesertTransfer.gateWeight` (formal/modern/OriginalDeterministicTransfer.lean:60-62) and
-- `DesertOctavian.originalMangoldtGate` (formal/modern/ActualGate.lean:28-30). His window is the taper
-- `n^(-1/2) (1 - log n / log X) cos(t log n)` (`DesertRoot.taperedClock`, RectangularReadout.lean:78-80). On our log line it is
-- the autocorrelation of a box of width `log X`, so `boxWave X t` below is the box carrying the wave `cos(t w)`.
-- Prime half: `two_primeComb_boxWave` (exact). Archimedean half on the exact box (Tom: "YOU NEED TO DO THINGS PROPERLY and NOT
-- TAKE SHORTCUTS"): Wiener–Khinchin for an even integrable function from Mathlib's `Real.fourier_mul_convolution_eq` and
-- `MeasureTheory.Integrable.fourierInv_fourier_eq` (`autocorr_eq_spectral_even`), the box transform and integrability of
-- `ĝ²` and `ĝ² k`, the Lévy form from these inputs (`arch_eq_levy_of`, the vendored `pairing_term`/`arch_eq_levy` proofs of
-- `Vendor/Nov02/LevyEnergy.lean` with the window lemmas replaced by hypotheses), `arch_box_tendsto`; both halves:
-- `weilForm_box_tendsto`. Intake only: not built, not in the DAG.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Vendor.Nov02.LevyEnergy
import Theorems.Thm_RH_Thesis_LevyEnergy_termK_eq_integral
import Theorems.Thm_RH_Thesis_CC_termK_nonneg
import Theorems.Thm_RH_BerryKeating_Density_archKernel_sub_log_tendsto
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_le_log_sharp
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_uv_dominance_sharp

open MeasureTheory Set Real
open scoped ArithmeticFunction

namespace DesertTransfer

noncomputable def gateWeight (X : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (n : ℝ)^(-(1 : ℝ)/2) *
    (1-Real.log (n : ℝ)/Real.log X)

end DesertTransfer

namespace DesertOctavian

/-- The original cosine gate, retaining all integers and therefore all prime powers. -/
noncomputable def originalMangoldtGate (X t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    DesertTransfer.gateWeight X n * Real.cos (t*Real.log n)

end DesertOctavian

namespace RH.Connections.SethWindow

/-- Seth's window on our log line: the box `|w| ≤ (log X)/2`, normalised so that `∫ φ² = 1`, carrying the wave `cos(t w)`. -/
noncomputable def boxWave (X t : ℝ) (w : ℝ) : ℝ :=
  if |w| ≤ Real.log X / 2 then (Real.sqrt (Real.log X))⁻¹ * Real.cos (t * w) else 0

lemma cos_mul_cos_eq (a b : ℝ) : Real.cos a * Real.cos b = (Real.cos (b - a) + Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

lemma boxWave_mul {X t u : ℝ} (hu : 0 ≤ u) (w : ℝ) :
    boxWave X t w * boxWave X t (w + u) =
      Set.indicator (Set.Icc (-(Real.log X / 2)) (Real.log X / 2 - u))
        (fun w => (Real.sqrt (Real.log X))⁻¹ ^ 2 * (Real.cos (t * w) * Real.cos (t * (w + u)))) w := by
  unfold boxWave
  by_cases h1 : |w| ≤ Real.log X / 2 <;> by_cases h2 : |w + u| ≤ Real.log X / 2
  · rw [if_pos h1, if_pos h2, Set.indicator_of_mem]
    · ring
    · rw [abs_le] at h1 h2
      exact ⟨h1.1, by linarith [h2.2]⟩
  · rw [if_pos h1, if_neg h2, mul_zero, Set.indicator_of_notMem]
    intro hm
    apply h2
    rw [abs_le]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · rw [if_neg h1, zero_mul, Set.indicator_of_notMem]
    intro hm
    apply h1
    rw [abs_le]
    exact ⟨hm.1, by linarith [hm.2]⟩
  · rw [if_neg h1, zero_mul, Set.indicator_of_notMem]
    intro hm
    apply h1
    rw [abs_le]
    exact ⟨hm.1, by linarith [hm.2]⟩

/-- The autocorrelation of Seth's window at `0 ≤ u ≤ log X`: half his taper times the wave, plus an oscillating edge term. -/
theorem autocorr_boxWave {X t u : ℝ} (hX : 1 < X) (ht : t ≠ 0) (hu : 0 ≤ u) (huL : u ≤ Real.log X) :
    RH.Thesis.autocorr (boxWave X t) u =
      (1 - u / Real.log X) * Real.cos (t * u) / 2 +
        Real.sin (t * (Real.log X - u)) / (2 * t * Real.log X) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  set L := Real.log X with hLdef
  unfold RH.Thesis.autocorr
  have hfun : (fun w => boxWave X t w * boxWave X t (w + u)) =
      Set.indicator (Set.Icc (-(L / 2)) (L / 2 - u))
        (fun w => (Real.sqrt L)⁻¹ ^ 2 * (Real.cos (t * w) * Real.cos (t * (w + u)))) := by
    funext w; exact boxWave_mul hu w
  rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ w : ℝ, HasDerivAt
      (fun w => (Real.sqrt L)⁻¹ ^ 2 * (w * Real.cos (t * u) / 2 + Real.sin (t * (2 * w + u)) / (4 * t)))
      ((Real.sqrt L)⁻¹ ^ 2 * (Real.cos (t * w) * Real.cos (t * (w + u)))) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => t * (2 * w + u)) (t * 2) w := by
      have := (((hasDerivAt_id w).const_mul (2 : ℝ)).add_const u).const_mul t
      simpa using this
    have h2 := (Real.hasDerivAt_sin (t * (2 * w + u))).comp w h1
    have h3 := ((hasDerivAt_id w).mul_const (Real.cos (t * u))).div_const 2
    have h4 := (h3.add (h2.div_const (4 * t))).const_mul ((Real.sqrt L)⁻¹ ^ 2)
    have h5 : HasDerivAt
        (fun w => (Real.sqrt L)⁻¹ ^ 2 * (w * Real.cos (t * u) / 2 + Real.sin (t * (2 * w + u)) / (4 * t)))
        ((Real.sqrt L)⁻¹ ^ 2 * (1 * Real.cos (t * u) / 2 + Real.cos (t * (2 * w + u)) * (t * 2) / (4 * t))) w := h4
    refine h5.congr_deriv ?_
    rw [cos_mul_cos_eq]
    have e1 : t * (w + u) - t * w = t * u := by ring
    have e2 : t * w + t * (w + u) = t * (2 * w + u) := by ring
    rw [e1, e2]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hsq : (Real.sqrt L)⁻¹ ^ 2 = 1 / L := by
    rw [inv_pow, Real.sq_sqrt hL.le, one_div]
  have e3 : t * (2 * (L / 2 - u) + u) = t * (L - u) := by ring
  have e4 : t * (2 * -(L / 2) + u) = -(t * (L - u)) := by ring
  simp only [hsq, e3, e4, Real.sin_neg]
  field_simp
  ring

/-- **Seth's gate is our prime comb on his window.** For `X > 1` and `t ≠ 0`, twice the prime comb of the Weil form at level `X`
on `boxWave X t` is Seth's `originalMangoldtGate X t` plus the edge sum `Σ_{n ≤ X} Λ(n) n^{-1/2} sin(t log(X/n)) / (t log X)`. -/
theorem two_primeComb_boxWave {X t : ℝ} (hX : 1 < X) (ht : t ≠ 0) :
    2 * RH.Thesis.primeComb X (boxWave X t) =
      DesertOctavian.originalMangoldtGate X t +
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n * (n : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.sin (t * (Real.log X - Real.log n)) / (t * Real.log X) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  -- the gate over `Icc 1`, the `n = 1` term being `Λ 1 = 0`
  have hgate : DesertOctavian.originalMangoldtGate X t =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, DesertTransfer.gateWeight X n * Real.cos (t * Real.log n) := by
    unfold DesertOctavian.originalMangoldtGate
    apply Finset.sum_subset
    · intro n hn
      have h := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    · intro n hn hnot
      have h := Finset.mem_Icc.mp hn
      have hn1 : n = 1 := by
        have h' : ¬(2 ≤ n ∧ n ≤ ⌊X⌋₊) := by simpa only [Finset.mem_Icc] using hnot
        omega
      subst hn1
      simp [DesertTransfer.gateWeight]
  rw [hgate]
  unfold RH.Thesis.primeComb
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have h := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1
  have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast h.2) (Nat.floor_le (by linarith))
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogX : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
  rw [autocorr_boxWave hX ht hlog0 hlogX]
  have hrp : (n : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
  unfold DesertTransfer.gateWeight
  rw [hrp]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  field_simp

/-! ## His exact window: the box carrying the wave -/

section box

open RH.Thesis

variable {X t : ℝ}

lemma boxWave_eq_indicator (X t : ℝ) : boxWave X t =
    Set.indicator (Set.Icc (-(Real.log X / 2)) (Real.log X / 2))
      (fun w => (Real.sqrt (Real.log X))⁻¹ * Real.cos (t * w)) := by
  funext w
  unfold boxWave
  by_cases h : |w| ≤ Real.log X / 2
  · rw [if_pos h, Set.indicator_of_mem (show w ∈ Set.Icc (-(Real.log X / 2)) (Real.log X / 2) from abs_le.mp h)]
  · rw [if_neg h, Set.indicator_of_notMem
      (fun hm : w ∈ Set.Icc (-(Real.log X / 2)) (Real.log X / 2) => h (abs_le.mpr hm))]

lemma boxWave_neg (X t w : ℝ) : boxWave X t (-w) = boxWave X t w := by
  unfold boxWave; simp only [abs_neg, mul_neg, Real.cos_neg]

lemma measurable_boxWave (X t : ℝ) : Measurable (boxWave X t) := by
  rw [boxWave_eq_indicator]
  exact (by fun_prop : Measurable fun w : ℝ => (Real.sqrt (Real.log X))⁻¹ * Real.cos (t * w)).indicator
    measurableSet_Icc

lemma integrable_boxWave (X t : ℝ) : Integrable (boxWave X t) := by
  rw [boxWave_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((by fun_prop : Continuous fun w : ℝ => (Real.sqrt (Real.log X))⁻¹ * Real.cos (t * w)).integrableOn_Icc)

lemma abs_boxWave_le (X t w : ℝ) : |boxWave X t w| ≤ (Real.sqrt (Real.log X))⁻¹ := by
  have h0 : 0 ≤ (Real.sqrt (Real.log X))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold boxWave
  split_ifs
  · rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)
  · simp [h0]

/-- The autocorrelation is even (any function: translate). -/
lemma autocorr_neg (g : ℝ → ℝ) (u : ℝ) : autocorr g (-u) = autocorr g u := by
  unfold autocorr
  rw [← integral_add_right_eq_self (fun w => g w * g (w + -u)) u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [add_neg_cancel_right]
  ring

lemma autocorr_boxWave_of_gt (X t : ℝ) {u : ℝ} (hu : Real.log X < u) : autocorr (boxWave X t) u = 0 := by
  unfold autocorr
  have : (fun w => boxWave X t w * boxWave X t (w + u)) = fun _ => 0 := by
    funext w
    unfold boxWave
    by_cases h1 : |w| ≤ Real.log X / 2
    · have h2 : ¬ |w + u| ≤ Real.log X / 2 := by
        intro h2; rw [abs_le] at h1 h2; linarith [h1.1, h2.2]
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  rw [this, integral_zero]

/-- The box autocorrelation's profile `Φ(v) = (1 − v/L) cos(tv)/2 + sin(t(L − v))/(2tL)`. -/
noncomputable def boxPhi (L t v : ℝ) : ℝ :=
  (1 - v / L) * Real.cos (t * v) / 2 + Real.sin (t * (L - v)) / (2 * t * L)

/-- **The box autocorrelation in closed form, for every `u`**: `A(u) = Φ(min(|u|, log X))`. -/
theorem autocorr_boxWave_closed (hX : 1 < X) (ht : t ≠ 0) (u : ℝ) :
    autocorr (boxWave X t) u = boxPhi (Real.log X) t (min |u| (Real.log X)) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have habs : autocorr (boxWave X t) u = autocorr (boxWave X t) |u| := by
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, autocorr_neg]
  rw [habs]
  by_cases hle : |u| ≤ Real.log X
  · rw [min_eq_left hle, autocorr_boxWave hX ht (abs_nonneg u) hle]
    unfold boxPhi
    ring
  · have hlt : Real.log X < |u| := not_le.mp hle
    rw [min_eq_right hlt.le, autocorr_boxWave_of_gt X t hlt]
    unfold boxPhi
    rw [div_self hL.ne']
    simp

lemma continuous_autocorr_boxWave (hX : 1 < X) (ht : t ≠ 0) :
    Continuous (fun u => autocorr (boxWave X t) u) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have : (fun u => autocorr (boxWave X t) u) = fun u => boxPhi (Real.log X) t (min |u| (Real.log X)) := by
    funext u; exact autocorr_boxWave_closed hX ht u
  rw [this]
  unfold boxPhi
  have h2 : (2 * t * Real.log X) ≠ 0 := by positivity
  fun_prop

end box

/-! ## Wiener–Khinchin for an even integrable function (no smoothness): convolution theorem + Fourier inversion -/

section spectral

open RH.Thesis
open scoped FourierTransform Convolution

variable {g : ℝ → ℝ}

lemma integral_sin_even (hge : ∀ w, g (-w) = g w) (c : ℝ) : ∫ w, g w * Real.sin (c * w) = 0 := by
  have h : ∫ w, g w * Real.sin (c * w) = ∫ w, -(g w * Real.sin (c * w)) := by
    conv_lhs => rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hge, mul_neg, Real.sin_neg, mul_neg]
  rw [integral_neg] at h
  linarith

lemma integrable_mul_bdd_trig (hgi : Integrable g) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ v, |f v| ≤ 1) :
    Integrable (fun w => g w * f w) :=
  hgi.mul_bdd (c := 1) hf.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs]; exact hb v)

/-- `𝓕 g (ξ) = ĝ(2πξ)` for an even integrable real `g`. -/
theorem fourier_even (hge : ∀ w, g (-w) = g w) (hgi : Integrable g) (ξ : ℝ) :
    𝓕 (fun w => (g w : ℂ)) ξ = ((cosTransform g (2 * Real.pi * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hfun : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (g v : ℂ))
      = fun v => ((g v * Real.cos (2 * Real.pi * ξ * v) : ℝ) : ℂ)
          + ((-(g v * Real.sin (2 * Real.pi * ξ * v)) : ℝ) : ℂ) * Complex.I := by
    funext v
    rw [smul_eq_mul, Complex.exp_mul_I]
    push_cast
    rw [show (-2 * (Real.pi : ℂ) * v * ξ) = -(2 * Real.pi * ξ * v) by ring, Complex.cos_neg, Complex.sin_neg]
    ring
  have hc := integrable_mul_bdd_trig hgi (f := fun v => Real.cos (2 * Real.pi * ξ * v)) (by fun_prop)
    (fun v => Real.abs_cos_le_one _)
  have hs := integrable_mul_bdd_trig hgi (f := fun v => Real.sin (2 * Real.pi * ξ * v)) (by fun_prop)
    (fun v => Real.abs_sin_le_one _)
  rw [hfun, integral_add hc.ofReal (hs.neg.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_neg, integral_sin_even hge]
  simp [cosTransform]

/-- The self-convolution of an even `g` is its autocorrelation. -/
theorem conv_eq_autocorr (hge : ∀ w, g (-w) = g w) (u : ℝ) :
    ((fun w => (g w : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun w => (g w : ℂ))) u = ((autocorr g u : ℝ) : ℂ) := by
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have : (fun s : ℝ => (g s : ℂ) * (g (u - s) : ℂ)) = fun s => ((g s * g (s + -u) : ℝ) : ℂ) := by
    funext s
    rw [show u - s = -(s + -u) by ring, hge]
    push_cast; ring
  rw [this, integral_complex_ofReal, ← autocorr_neg g u]
  rfl

/-- **Wiener–Khinchin for an even integrable `g`** with continuous autocorrelation and integrable `ĝ²`:
`A_g(u) = (1/π) ∫₀^∞ ĝ(τ)² cos(τu) dτ`. -/
theorem autocorr_eq_spectral_even (hge : ∀ w, g (-w) = g w) (hgi : Integrable g)
    (hAc : Continuous fun u => autocorr g u) (hĝ : Integrable fun τ => cosTransform g τ ^ 2) (u : ℝ) :
    autocorr g u = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u) := by
  set G : ℝ → ℂ := fun w => (g w : ℂ) with hG
  have hGi : Integrable G := hgi.ofReal
  set F := G ⋆[ContinuousLinearMap.mul ℂ ℂ] G with hFdef
  have hFeq : ∀ v, F v = ((autocorr g v : ℝ) : ℂ) := conv_eq_autocorr hge
  have hFi : Integrable F := hGi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hGi
  have hFF : ∀ ξ, 𝓕 F ξ = ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [hFdef, Real.fourier_mul_convolution_eq hGi hGi ξ, hG, fourier_even hge hgi]
    push_cast; ring
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  have hhi : Integrable (fun ξ : ℝ => cosTransform g (2 * Real.pi * ξ) ^ 2) := hĝ.comp_mul_left' hne
  have hFFi : Integrable (𝓕 F) := by
    have : (𝓕 F) = fun ξ => ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := funext hFF
    rw [this]; exact hhi.ofReal
  have hcontF : ContinuousAt F u := by
    have : F = fun v => ((autocorr g v : ℝ) : ℂ) := funext hFeq
    rw [this]; exact (Complex.continuous_ofReal.comp hAc).continuousAt
  have hinv := hFi.fourierInv_fourier_eq hFFi hcontF
  rw [Real.fourierInv_eq, hFeq] at hinv
  -- the integrand, explicitly
  have hpt : ∀ ξ : ℝ, (𝐞 (inner ℝ ξ u) • 𝓕 F ξ)
      = ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I) := by
    intro ξ
    have hin : (inner ℝ ξ u : ℝ) = ξ * u := by simp [mul_comm]
    rw [hFF, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hin,
      show 2 * Real.pi * (ξ * u) = 2 * Real.pi * ξ * u by ring, mul_comm]
  simp_rw [hpt] at hinv
  have hcont : Continuous (fun ξ : ℝ => ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)
        * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)) := by
    have hc : Continuous (cosTransform g) := by
      unfold cosTransform
      refine continuous_of_dominated (bound := fun w => |g w|)
        (fun τ => (integrable_mul_bdd_trig hgi (f := fun v => Real.cos (τ * v)) (by fun_prop)
          (fun v => Real.abs_cos_le_one _)).aestronglyMeasurable)
        (fun τ => Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        hgi.abs (Filter.Eventually.of_forall fun w => by fun_prop)
    fun_prop
  have hint : Integrable (fun ξ : ℝ => ((cosTransform g (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)
        * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * Complex.I)) := by
    refine hhi.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  have hre := congrArg Complex.re hinv
  have h2 := integral_re hint
  simp only [RCLike.re_to_complex] at h2
  rw [← h2, Complex.ofReal_re] at hre
  have hreal : (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2 * Real.cos (2 * Real.pi * w * u))
      = autocorr g u := by
    rw [← hre]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  -- rescale and fold (as `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real`)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  set Φ : ℝ → ℝ := fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u) with hΦ
  have hcm : (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2 * Real.cos (2 * Real.pi * w * u))
      = ∫ w : ℝ, Φ (2 * Real.pi * w) := by congr 1
  have hscale : (∫ w : ℝ, Φ (2 * Real.pi * w)) = |(2 * Real.pi)⁻¹| • ∫ τ : ℝ, Φ τ :=
    MeasureTheory.Measure.integral_comp_mul_left Φ (2 * Real.pi)
  have hΦ_even : ∀ τ, Φ (-τ) = Φ τ := by
    intro τ
    simp only [hΦ]
    rw [RH.Thesis.LevyEnergy.cosTransform_neg', show -τ * u = -(τ * u) by ring, Real.cos_neg]
  have hfold : (∫ τ : ℝ, Φ τ) = 2 * ∫ τ in Set.Ioi (0 : ℝ), Φ τ := by
    have habs : (fun τ : ℝ => Φ τ) = fun τ : ℝ => Φ |τ| := by
      funext τ
      rcases abs_cases τ with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, hΦ_even]
    conv_lhs => rw [habs]
    exact integral_comp_abs (f := Φ)
  rw [hcm, hscale, hfold, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), smul_eq_mul] at hreal
  rw [← hreal]
  field_simp

end spectral

/-! ## The box's transform: an explicit formula, `ĝ²` integrable, `ĝ² k` integrable -/

section boxFourier

open RH.Thesis

/-- `I_a(ν) = ∫_{−a}^{a} cos(ν w) dw`. -/
noncomputable def cosInt (a ν : ℝ) : ℝ := ∫ w in (-a)..a, Real.cos (ν * w)

lemma abs_cosInt_le {a : ℝ} (ha : 0 ≤ a) (ν : ℝ) : |cosInt a ν| ≤ 2 * a := by
  unfold cosInt
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a) (C := 1)
    (f := fun w => Real.cos (ν * w)) (fun w _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, show a - -a = 2 * a by ring, abs_of_nonneg (show (0 : ℝ) ≤ 2 * a by linarith),
    one_mul] at h
  exact h

lemma mul_cosInt (a ν : ℝ) : ν * cosInt a ν = 2 * Real.sin (ν * a) := by
  by_cases hν : ν = 0
  · simp [hν]
  unfold cosInt
  rw [intervalIntegral.integral_comp_mul_left (fun w => Real.cos w) hν, integral_cos, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hν, one_mul, mul_neg, Real.sin_neg]
  ring

lemma cosInt_sq_le {a : ℝ} (ha : 0 ≤ a) (ν : ℝ) : cosInt a ν ^ 2 ≤ (4 * a ^ 2 + 4) * (1 + ν ^ 2)⁻¹ := by
  have h1 := abs_cosInt_le ha ν
  have h2 := mul_cosInt a ν
  have hs := Real.abs_sin_le_one (ν * a)
  have hI2 : cosInt a ν ^ 2 ≤ (2 * a) ^ 2 := by
    have := abs_nonneg (cosInt a ν)
    nlinarith [sq_abs (cosInt a ν)]
  have hnI2 : (ν * cosInt a ν) ^ 2 ≤ 4 := by
    rw [h2]
    have : Real.sin (ν * a) ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.sin (ν * a)), abs_nonneg (Real.sin (ν * a))]
    nlinarith
  rw [le_mul_inv_iff₀ (by positivity)]
  nlinarith

/-- **The box's transform, exactly**: `ĝ(τ) = (log X)^{-1/2}/2 · (I(τ − t) + I(τ + t))`, `a = (log X)/2`. -/
theorem cosTransform_boxWave {X : ℝ} (hX : 1 < X) (t τ : ℝ) :
    cosTransform (boxWave X t) τ = (Real.sqrt (Real.log X))⁻¹ / 2 *
      (cosInt (Real.log X / 2) (τ - t) + cosInt (Real.log X / 2) (τ + t)) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  set c := (Real.sqrt (Real.log X))⁻¹ with hc
  unfold cosTransform cosInt
  rw [boxWave_eq_indicator]
  have hind : (fun w => Set.indicator (Set.Icc (-(Real.log X / 2)) (Real.log X / 2))
      (fun w => c * Real.cos (t * w)) w * Real.cos (τ * w))
      = Set.indicator (Set.Icc (-(Real.log X / 2)) (Real.log X / 2))
          (fun w => c * Real.cos (t * w) * Real.cos (τ * w)) := by
    funext w
    by_cases hw : w ∈ Set.Icc (-(Real.log X / 2)) (Real.log X / 2)
    · simp only [Set.indicator_of_mem hw]
    · simp only [Set.indicator_of_notMem hw, zero_mul]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hpt : ∀ w, c * Real.cos (t * w) * Real.cos (τ * w)
      = c / 2 * (Real.cos ((τ - t) * w) + Real.cos ((τ + t) * w)) := by
    intro w
    rw [mul_assoc, cos_mul_cos_eq, show τ * w - t * w = (τ - t) * w by ring,
      show t * w + τ * w = (τ + t) * w by ring]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun w : ℝ => Real.cos ((τ - t) * w)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun w : ℝ => Real.cos ((τ + t) * w)).intervalIntegrable _ _)]

/-- The majorant constant. -/
noncomputable def boxM (X : ℝ) : ℝ :=
  (Real.sqrt (Real.log X))⁻¹ ^ 2 / 2 * (4 * (Real.log X / 2) ^ 2 + 4)

lemma cosTransform_boxWave_sq_le {X : ℝ} (hX : 1 < X) (t τ : ℝ) :
    cosTransform (boxWave X t) τ ^ 2 ≤ boxM X * ((1 + (τ - t) ^ 2)⁻¹ + (1 + (τ + t) ^ 2)⁻¹) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have ha : 0 ≤ Real.log X / 2 := by linarith
  rw [cosTransform_boxWave hX]
  have h1 := cosInt_sq_le ha (τ - t)
  have h2 := cosInt_sq_le ha (τ + t)
  set A := cosInt (Real.log X / 2) (τ - t)
  set B := cosInt (Real.log X / 2) (τ + t)
  set c := (Real.sqrt (Real.log X))⁻¹
  have hsq : (c / 2 * (A + B)) ^ 2 ≤ c ^ 2 / 2 * (A ^ 2 + B ^ 2) := by
    nlinarith [sq_nonneg (A - B), sq_nonneg c]
  unfold boxM
  calc (c / 2 * (A + B)) ^ 2 ≤ c ^ 2 / 2 * (A ^ 2 + B ^ 2) := hsq
    _ ≤ c ^ 2 / 2 * ((4 * (Real.log X / 2) ^ 2 + 4) * (1 + (τ - t) ^ 2)⁻¹
          + (4 * (Real.log X / 2) ^ 2 + 4) * (1 + (τ + t) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

lemma continuous_cosTransform {g : ℝ → ℝ} (hgi : Integrable g) : Continuous (cosTransform g) := by
  unfold cosTransform
  refine continuous_of_dominated (bound := fun w => |g w|)
    (fun τ => (integrable_mul_bdd_trig hgi (f := fun v => Real.cos (τ * v)) (by fun_prop)
      (fun v => Real.abs_cos_le_one _)).aestronglyMeasurable)
    (fun τ => Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    hgi.abs (Filter.Eventually.of_forall fun w => by fun_prop)

lemma integrable_majorant (t : ℝ) :
    Integrable (fun τ : ℝ => (1 + (τ - t) ^ 2)⁻¹ + (1 + (τ + t) ^ 2)⁻¹) :=
  (integrable_inv_one_add_sq.comp_sub_right t).add (integrable_inv_one_add_sq.comp_add_right t)

/-- `ĝ²` is integrable for the box. -/
theorem integrable_cosTransform_boxWave_sq {X : ℝ} (hX : 1 < X) (t : ℝ) :
    Integrable (fun τ => cosTransform (boxWave X t) τ ^ 2) := by
  refine ((integrable_majorant t).const_mul (boxM X)).mono'
    ((continuous_cosTransform (integrable_boxWave X t)).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact cosTransform_boxWave_sq_le hX t τ

/-- `|k(τ)| ≤ K₁ + 2√τ` on `τ ≥ 0`, `K₁ = |k(0)| + |k(3)| + 6`. -/
theorem abs_archKernel_le {τ : ℝ} (hτ : 0 ≤ τ) :
    |archKernel τ| ≤ (|archKernel 0| + |archKernel 3| + 6) + 2 * Real.sqrt τ := by
  have hlow : archKernel 0 ≤ archKernel τ := RH.Thesis.Golden.archKernel_mono le_rfl hτ
  have hsq : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hup : archKernel τ ≤ |archKernel 3| + 6 + 2 * Real.sqrt τ := by
    by_cases h3 : τ ≤ 3
    · have := RH.Thesis.Golden.archKernel_mono hτ h3
      have := le_abs_self (archKernel 3)
      linarith
    · have h3' : 3 ≤ τ := by linarith
      have hk := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp h3'
      have hτpos : 0 < τ := by linarith
      have hlog1 : Real.log (τ / (2 * Real.pi)) ≤ Real.log τ := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      have hlog2 : Real.log τ ≤ τ ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hτ (by norm_num)
      rw [← Real.sqrt_eq_rpow] at hlog2
      have h17 : 17 / τ ≤ 6 := by rw [div_le_iff₀ hτpos]; linarith
      have := abs_nonneg (archKernel 3)
      linarith
  rw [abs_le]
  constructor
  · have := neg_abs_le (archKernel 0)
    have := abs_nonneg (archKernel 3)
    linarith
  · have := abs_nonneg (archKernel 0)
    linarith

lemma continuous_inv_mul_sqrt : Continuous (fun τ : ℝ => (1 + τ ^ 2)⁻¹ * Real.sqrt τ) :=
  ((by fun_prop : Continuous fun τ : ℝ => 1 + τ ^ 2).inv₀ (fun τ => by positivity)).mul Real.continuous_sqrt

lemma integrableOn_inv_mul_sqrt : IntegrableOn (fun τ : ℝ => (1 + τ ^ 2)⁻¹ * Real.sqrt τ) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · exact (continuous_inv_mul_sqrt.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) one_pos).mono' ?_ ?_
    · exact continuous_inv_mul_sqrt.aestronglyMeasurable.restrict
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun τ hτ => ?_
      have hτ1 : 1 < τ := hτ
      have hτ0 : 0 < τ := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have he : τ ^ (-(3 / 2) : ℝ) = Real.sqrt τ * (τ ^ 2)⁻¹ := by
        rw [show (-(3 / 2) : ℝ) = 1 / 2 + (-2 : ℝ) by norm_num, Real.rpow_add hτ0, Real.rpow_neg hτ0.le,
          ← Real.sqrt_eq_rpow]
        norm_cast
      rw [he, mul_comm]
      gcongr
      linarith

/-- `ĝ² k` is integrable on `(0, ∞)` for the box. -/
theorem integrableOn_cosTransform_boxWave_sq_arch {X : ℝ} (hX : 1 < X) (t : ℝ) :
    IntegrableOn (fun τ => cosTransform (boxWave X t) τ ^ 2 * archKernel τ) (Set.Ioi 0) := by
  set K₁ := |archKernel 0| + |archKernel 3| + 6 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hM : 0 ≤ boxM X := by unfold boxM; positivity
  set P := 4 * (1 + t ^ 2) with hP
  have hbound : IntegrableOn (fun τ : ℝ => boxM X * P * ((1 + τ ^ 2)⁻¹ * K₁ + 2 * ((1 + τ ^ 2)⁻¹ * Real.sqrt τ)))
      (Set.Ioi 0) := by
    refine ((integrable_inv_one_add_sq.integrableOn.mul_const K₁).add
      (integrableOn_inv_mul_sqrt.const_mul 2)).const_mul _
  refine hbound.mono' ?_ ?_
  · exact (((continuous_cosTransform (integrable_boxWave X t)).pow 2).mul
      RH.ArchEnclosure.continuous_archKernel).aestronglyMeasurable.restrict
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hk := abs_archKernel_le hτ0
    have hg := cosTransform_boxWave_sq_le hX t τ
    -- Peetre: (1 + (τ ∓ t)²)⁻¹ ≤ 2(1 + t²)(1 + τ²)⁻¹
    have hpe : ∀ s : ℝ, s = τ - t ∨ s = τ + t → (1 + s ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2) * (1 + τ ^ 2)⁻¹ := by
      intro s hs
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have : 1 + τ ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + s ^ 2) := by
        rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (τ - 2 * t), sq_nonneg t, sq_nonneg (τ - t),
          sq_nonneg (τ + t), sq_nonneg (t * (τ - t)), sq_nonneg (t * (τ + t))]
      calc (1 : ℝ) = (1 + τ ^ 2) * (1 + τ ^ 2)⁻¹ := by field_simp
        _ ≤ 2 * (1 + t ^ 2) * (1 + s ^ 2) * (1 + τ ^ 2)⁻¹ := by gcongr
        _ = 2 * (1 + t ^ 2) * (1 + τ ^ 2)⁻¹ * (1 + s ^ 2) := by ring
    have h1 := hpe (τ - t) (Or.inl rfl)
    have h2 := hpe (τ + t) (Or.inr rfl)
    have hsum : (1 + (τ - t) ^ 2)⁻¹ + (1 + (τ + t) ^ 2)⁻¹ ≤ P * (1 + τ ^ 2)⁻¹ := by rw [hP]; linarith
    have hnn : 0 ≤ (1 + (τ - t) ^ 2)⁻¹ + (1 + (τ + t) ^ 2)⁻¹ := by positivity
    calc cosTransform (boxWave X t) τ ^ 2 * |archKernel τ|
        ≤ (boxM X * ((1 + (τ - t) ^ 2)⁻¹ + (1 + (τ + t) ^ 2)⁻¹)) * (K₁ + 2 * Real.sqrt τ) :=
          mul_le_mul hg hk (abs_nonneg _) (by positivity)
      _ ≤ (boxM X * (P * (1 + τ ^ 2)⁻¹)) * (K₁ + 2 * Real.sqrt τ) := by gcongr
      _ = boxM X * P * ((1 + τ ^ 2)⁻¹ * K₁ + 2 * ((1 + τ ^ 2)⁻¹ * Real.sqrt τ)) := by ring

end boxFourier

/-! ## The Lévy form of the archimedean term, from its analytic inputs (the vendored `pairing_term` and `arch_eq_levy`
proofs of `Vendor/Nov02/LevyEnergy.lean`, with the window lemmas replaced by hypotheses) -/

section levyGeneric

open RH.Thesis RH.Thesis.CC RH.Thesis.LevyEnergy

variable {g : ℝ → ℝ}

/-- Pairing a Lorentzian tail with `ĝ²`, from Plancherel and Wiener–Khinchin. -/
theorem pairing_term_of (hg2 : Integrable fun τ => cosTransform g τ ^ 2) (hgc : Continuous (cosTransform g))
    (hpl : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 = Real.pi * ∫ w, g w ^ 2)
    (hwk : ∀ u, autocorr g u = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u))
    (n : ℕ) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ u in Set.Ioi (0 : ℝ),
          2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hg2' : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) := hg2.integrableOn
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  set F : ℝ → ℝ → ℝ := fun τ u =>
    cosTransform g τ ^ 2 * (2 * Real.exp (-b * u) * (1 - Real.cos (τ * u))) with hFdef
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0) with hμ
  have hprod : Integrable (fun z : ℝ × ℝ => (4 * cosTransform g z.1 ^ 2) * Real.exp (-b * z.2))
      (μ.prod μ) := (hg2'.const_mul 4).mul_prod hexp
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hprod.mono' ?_ ?_
    · have hc : Continuous (Function.uncurry F) := by
        have hc1 : Continuous (fun z : ℝ × ℝ => cosTransform g z.1) := hgc.comp continuous_fst
        have hc2 : Continuous (fun z : ℝ × ℝ => Real.exp (-b * z.2)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        have hc3 : Continuous (fun z : ℝ × ℝ => Real.cos (z.1 * z.2)) :=
          Real.continuous_cos.comp (continuous_fst.mul continuous_snd)
        simp only [hFdef]
        exact (hc1.pow 2).mul ((continuous_const.mul hc2).mul (continuous_const.sub hc3))
      exact hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, hFdef]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-b * z.2))]
      have h1 : |1 - Real.cos (z.1 * z.2)| ≤ 2 := by
        have := Real.abs_cos_le_one (z.1 * z.2)
        rw [abs_le] at this ⊢
        constructor <;> linarith
      have h2 : 0 ≤ cosTransform g z.1 ^ 2 * (2 * Real.exp (-b * z.2)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hτ : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ τ, ∫ u, F τ u ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [RH.Thesis.LevyEnergy.termK_eq_integral n τ, ← MeasureTheory.integral_const_mul]
  have hswap : (∫ τ, ∫ u, F τ u ∂μ ∂μ) = ∫ u, ∫ τ, F τ u ∂μ ∂μ :=
    MeasureTheory.integral_integral_swap hFint
  have hinner : ∀ u : ℝ, (∫ τ, F τ u ∂μ)
      = 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)) := by
    intro u
    have hcos : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u)) (Set.Ioi 0) := by
      have hmul : IntegrableOn (fun τ => Real.cos (τ * u) * cosTransform g τ ^ 2) (Set.Ioi 0) := by
        refine Integrable.bdd_mul (c := 1) hg2' ?_ ?_
        · exact (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * u)).aestronglyMeasurable.restrict
        · filter_upwards with τ
          simpa using Real.abs_cos_le_one (τ * u)
      exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
    have hpt : (fun τ => F τ u) = fun τ => (2 * Real.exp (-b * u))
        * (cosTransform g τ ^ 2 - cosTransform g τ ^ 2 * Real.cos (τ * u)) := by
      funext τ; simp only [hFdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hg2' hcos, hpl]
    have hwk' : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u))
        = Real.pi * autocorr g u := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hwk u, ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    rw [hwk']
    ring
  rw [hτ, hswap]
  simp_rw [hinner]
  rw [show (fun u : ℝ => 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)))
      = fun u : ℝ => Real.pi * (2 * Real.exp (-b * u) * ((∫ w, g w ^ 2) - autocorr g u)) by
      funext u; ring]
  rw [MeasureTheory.integral_const_mul]
  field_simp

/-- **The Lévy form `(1/π)∫ĝ²k = k(0)∫g² + E(g)`** from its analytic inputs. -/
theorem arch_eq_levy_of (hg2 : Integrable fun τ => cosTransform g τ ^ 2) (hgc : Continuous (cosTransform g))
    (hpl : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 = Real.pi * ∫ w, g w ^ 2)
    (hwk : ∀ u, autocorr g u = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u))
    (hk : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0)) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ w, g w ^ 2) + levyEnergy g := by
  have hg2' : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) := hg2.integrableOn
  have hdiff : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      (Set.Ioi 0) := by
    refine (hk.sub (hg2'.const_mul (archKernel 0))).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform g τ ^ 2 * termK n τ) (Set.Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => termK n τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2'
        (termK_continuous n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← MeasureTheory.integral_finsetSum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [archKernel_series τ, add_sub_cancel_left, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (summable_termK τ).sum_le_tsum (Finset.range N) (fun n _ => termK_nonneg n τ)
  have hsumInt : Summable (fun n : ℕ =>
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (termK_nonneg n τ)) hpartial
  have hnn : ∀ n : ℕ, ∀ τ : ℝ, 0 ≤ cosTransform g τ ^ 2 * termK n τ :=
    fun n τ => mul_nonneg (sq_nonneg _) (termK_nonneg n τ)
  have hinter : (∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
      = ∑' n : ℕ, ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    refine MeasureTheory.integral_tsum (fun n => (hterm_int n).aestronglyMeasurable) ?_
    have heq : ∀ n : ℕ, (∫⁻ τ in Set.Ioi (0 : ℝ), ‖cosTransform g τ ^ 2 * termK n τ‖ₑ)
        = ENNReal.ofReal (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) := by
      intro n
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hterm_int n)
        (Filter.Eventually.of_forall (hnn n))]
      refine lintegral_congr fun τ => ?_
      rw [Real.enorm_eq_ofReal (hnn n τ)]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioi
      fun τ _ => hnn n τ) hsumInt]
    exact ENNReal.ofReal_ne_top
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2)
        + ∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
    have hpt : ∀ τ : ℝ, cosTransform g τ ^ 2 * archKernel τ
        = archKernel 0 * cosTransform g τ ^ 2
          + ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
      intro τ
      rw [archKernel_series τ, mul_add, ← tsum_mul_left]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ,
      MeasureTheory.integral_add (hg2'.const_mul _) ?_, MeasureTheory.integral_const_mul]
    · have : (fun τ => ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
          = fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
        funext τ
        rw [archKernel_series τ, add_sub_cancel_left, tsum_mul_left]
      rw [this]
      exact hdiff
  rw [hsplit, hinter, hpl]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hE : levyEnergy g = (1 / Real.pi) * ∑' n : ℕ,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    unfold levyEnergy levyTerm
    rw [← tsum_mul_left]
    exact tsum_congr fun n => (pairing_term_of hg2 hgc hpl hwk n).symm
  rw [hE]
  field_simp

end levyGeneric

/-! ## The archimedean half on his exact box -/

section boxArch

open RH.Thesis RH.Thesis.CC RH.Thesis.LevyEnergy Filter Topology

/-- Riemann–Lebesgue, cosine form (as in `SethWindowArch.rl_cos`). -/
theorem rl_cos {f : ℝ → ℝ} (hf : Integrable f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => ∫ v, f v * Real.cos (c * t * v)) atTop (𝓝 0) := by
  set F : ℝ → ℂ := fun v => (f v : ℂ) with hF
  have hRL := Real.zero_at_infty_fourier F
  have hlim : Tendsto (fun t : ℝ => c * t / (2 * Real.pi)) atTop atTop := by
    apply Tendsto.atTop_div_const (by positivity)
    exact Tendsto.const_mul_atTop hc tendsto_id
  have h2 := (Complex.continuous_re.tendsto 0).comp ((hRL.mono_left atTop_le_cocompact).comp hlim)
  simp only [Complex.zero_re] at h2
  refine h2.congr (fun t => ?_)
  simp only [Function.comp_apply]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint : Integrable (fun v : ℝ =>
      Complex.exp (↑(-2 * Real.pi * v * (c * t / (2 * Real.pi))) * Complex.I) • F v) := by
    have hFi : Integrable F := hf.ofReal
    have := hFi.bdd_mul (c := 1) (f := fun v : ℝ =>
        Complex.exp (↑(-2 * Real.pi * v * (c * t / (2 * Real.pi))) * Complex.I))
      (by fun_prop) (Filter.Eventually.of_forall fun v => by
        rw [Complex.norm_exp_ofReal_mul_I])
    simpa [smul_eq_mul] using this
  have h3 := integral_re hint
  simp only [RCLike.re_to_complex] at h3
  rw [← h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [hF, smul_eq_mul]
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have : -2 * Real.pi * v * (c * t / (2 * Real.pi)) = -(c * t * v) := by
    field_simp
  rw [this, Real.cos_neg, mul_comm]

lemma le_exp_half {b u : ℝ} (hb : 0 < b) : u ≤ 2 / b * Real.exp (b * u / 2) := by
  have h := Real.add_one_le_exp (b * u / 2)
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  have : u * b = b * u := mul_comm u b
  linarith

lemma e_mul_bound {b C u y : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hu : 0 < u) (hy : |y| ≤ C * |u|) :
    |2 * Real.exp (-b * u) * y| ≤ C * (4 / b) * Real.exp (-(b / 2) * u) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-b * u)), abs_of_pos hu] at *
  have hle := le_exp_half (u := u) hb
  have he : Real.exp (-b * u) * Real.exp (b * u / 2) = Real.exp (-(b / 2) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * Real.exp (-b * u) * |y| ≤ 2 * Real.exp (-b * u) * (C * u) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ 2 * Real.exp (-b * u) * (C * (2 / b * Real.exp (b * u / 2))) := by gcongr
    _ = C * (4 / b) * (Real.exp (-b * u) * Real.exp (b * u / 2)) := by ring
    _ = C * (4 / b) * Real.exp (-(b / 2) * u) := by rw [he]

lemma integrableOn_bound {b c : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u => c * Real.exp (-(b / 2) * u)) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 0).const_mul c

lemma integral_bound {b c : ℝ} (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), c * Real.exp (-(b / 2) * u)) = c * (2 / b) := by
  rw [integral_const_mul, RH.Thesis.LevyEnergy.integral_exp_neg_Ioi (b / 2) (by linarith)]
  field_simp

lemma summable_bound (C : ℝ) : Summable (fun n : ℕ => C * (8 / (2 * (n : ℝ) + 1 / 2) ^ 2)) := by
  have h := (Real.summable_one_div_nat_add_rpow (1 / 4) 2).mpr (by norm_num)
  refine (h.mul_left (2 * C)).congr (fun n => ?_)
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [abs_of_pos hp, Real.rpow_two]
  field_simp
  ring

variable {X t : ℝ}

lemma sq_eq_autocorr_zero (g : ℝ → ℝ) : (∫ w, g w ^ 2) = autocorr g 0 := by
  unfold autocorr; simp [sq]

/-- `∫ g² = ½ + sin(tL)/(2tL)` for the box wave. -/
lemma sq_boxWave (hX : 1 < X) (ht : t ≠ 0) :
    (∫ w, boxWave X t w ^ 2) = 1 / 2 + Real.sin (t * Real.log X) / (2 * t * Real.log X) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  rw [sq_eq_autocorr_zero, autocorr_boxWave hX ht le_rfl hL.le]
  simp

/-- The box's Lévy form. -/
theorem arch_eq_levy_box (hX : 1 < X) (ht : t ≠ 0) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform (boxWave X t) τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ w, boxWave X t w ^ 2) + levyEnergy (boxWave X t) := by
  have hg2 := integrable_cosTransform_boxWave_sq hX t
  have hgc := continuous_cosTransform (integrable_boxWave X t)
  have hwk := autocorr_eq_spectral_even (boxWave_neg X t) (integrable_boxWave X t)
    (continuous_autocorr_boxWave hX ht) hg2
  have hpl : ∫ τ in Set.Ioi (0 : ℝ), cosTransform (boxWave X t) τ ^ 2 = Real.pi * ∫ w, boxWave X t w ^ 2 := by
    have h0 := hwk 0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    rw [sq_eq_autocorr_zero, h0]
    field_simp
  exact arch_eq_levy_of hg2 hgc hpl hwk (integrableOn_cosTransform_boxWave_sq_arch hX t)

/-- The remainder `R_t(u) = A(0) − A(u) − ½(1 − cos tu)`. -/
noncomputable def remB (X t u : ℝ) : ℝ :=
  autocorr (boxWave X t) 0 - autocorr (boxWave X t) u - 1 / 2 * (1 - Real.cos (t * u))

/-- The remainder in closed form, `u ≥ 0`: `½cos(tu)·min(u,L)/L + (sin tL − sin t(L − min(u,L)))/(2tL)`. -/
lemma remB_eq (hX : 1 < X) (ht : t ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    remB X t u = 1 / 2 * Real.cos (t * u) * (min u (Real.log X) / Real.log X)
      + (Real.sin (t * Real.log X) - Real.sin (t * (Real.log X - min u (Real.log X)))) / (2 * t * Real.log X) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  unfold remB
  rw [autocorr_boxWave_closed hX ht 0, autocorr_boxWave_closed hX ht u, abs_zero, abs_of_nonneg hu,
    min_eq_left hL.le]
  unfold boxPhi
  simp only [mul_zero, Real.cos_zero, sub_zero, zero_div, mul_one]
  by_cases hle : u ≤ Real.log X
  · rw [min_eq_left hle]
    field_simp
    ring
  · have hlt : Real.log X < u := not_le.mp hle
    rw [min_eq_right hlt.le, div_self hL.ne']
    field_simp
    ring

lemma abs_remB_le (hX : 1 < X) (ht : 0 < t) {u : ℝ} (hu : 0 ≤ u) :
    |remB X t u| ≤ 1 / Real.log X * |u| := by
  have hL : 0 < Real.log X := Real.log_pos hX
  rw [remB_eq hX ht.ne' hu, abs_of_nonneg hu]
  set v := min u (Real.log X)
  have hv0 : 0 ≤ v := le_min hu hL.le
  have hvu : v ≤ u := min_le_left _ _
  have hvL : 0 ≤ v / Real.log X := div_nonneg hv0 hL.le
  have h1 : |1 / 2 * Real.cos (t * u) * (v / Real.log X)| ≤ 1 / 2 * (v / Real.log X) := by
    calc |1 / 2 * Real.cos (t * u) * (v / Real.log X)| = 1 / 2 * |Real.cos (t * u)| * (v / Real.log X) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hvL]
      _ ≤ 1 / 2 * 1 * (v / Real.log X) := by gcongr; exact Real.abs_cos_le_one _
      _ = 1 / 2 * (v / Real.log X) := by ring
  have h2 : |(Real.sin (t * Real.log X) - Real.sin (t * (Real.log X - v))) / (2 * t * Real.log X)|
      ≤ v / (2 * Real.log X) := by
    have h2tL : (0 : ℝ) < 2 * t * Real.log X := by positivity
    have h2L : (0 : ℝ) < 2 * Real.log X := by positivity
    rw [abs_div, abs_of_pos h2tL, div_le_div_iff₀ h2tL h2L]
    have hs := Real.abs_sin_sub_sin_le (t * Real.log X) (t * (Real.log X - v))
    rw [show t * Real.log X - t * (Real.log X - v) = t * v by ring, abs_of_nonneg (mul_nonneg ht.le hv0)] at hs
    have := mul_le_mul_of_nonneg_right hs h2L.le
    nlinarith
  calc |1 / 2 * Real.cos (t * u) * (v / Real.log X)
          + (Real.sin (t * Real.log X) - Real.sin (t * (Real.log X - v))) / (2 * t * Real.log X)|
      ≤ 1 / 2 * (v / Real.log X) + v / (2 * Real.log X) := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = v / Real.log X := by field_simp; ring
    _ ≤ 1 / Real.log X * u := by rw [div_eq_mul_one_div, mul_comm]; gcongr

lemma continuous_remB (hX : 1 < X) (ht : t ≠ 0) : Continuous (fun u => remB X t u) := by
  unfold remB
  have := continuous_autocorr_boxWave hX ht
  fun_prop

/-- `r_n(t) = ∫₀^∞ 2e^{−(2n+½)u} R_t(u) du`. -/
noncomputable def rnB (X t : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * remB X t u

lemma integrableOn_e_remB (hX : 1 < X) (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * remB X t u) (Set.Ioi 0) := by
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
  have hL : 0 < Real.log X := Real.log_pos hX
  refine Integrable.mono' (integrableOn_bound (c := 1 / Real.log X * (4 / (2 * (n : ℝ) + 1 / 2))) hb)
    ((by fun_prop : Continuous fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)).mul
      (continuous_remB hX ht.ne')).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Real.norm_eq_abs]
  have := e_mul_bound (b := 2 * (n : ℝ) + 1 / 2) (C := 1 / Real.log X) (y := remB X t u) hb (by positivity) hu
    (abs_remB_le hX ht (le_of_lt hu))
  simpa [neg_add, neg_mul] using this

/-- `levyTerm g_t n = ½ termK n t + r_n(t)` for the box. -/
theorem levyTerm_split_box (hX : 1 < X) (ht : 0 < t) (n : ℕ) :
    levyTerm (boxWave X t) n = 1 / 2 * termK n t + rnB X t n := by
  rw [RH.Thesis.LevyEnergy.termK_eq_integral n t]
  unfold levyTerm rnB
  have hexp : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * (n : ℝ) + 1 / 2))
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) 0).const_mul 2
  have hcos : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (1 - Real.cos (t * u)))
      (Set.Ioi 0) := by
    have := Integrable.bdd_mul (c := 2) hexp
      (f := fun u : ℝ => 1 - Real.cos (t * u)) (by fun_prop) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        have h1 := Real.neg_one_le_cos (t * u)
        have h2 := Real.cos_le_one (t * u)
        rw [abs_le]; constructor <;> linarith)
    exact this.congr (Filter.Eventually.of_forall fun u => by simp only; ring)
  have hpt : ∀ u, 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) *
      ((∫ w, boxWave X t w ^ 2) - autocorr (boxWave X t) u)
      = 1 / 2 * (2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (1 - Real.cos (t * u)))
        + 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * remB X t u := by
    intro u
    rw [sq_eq_autocorr_zero]
    unfold remB
    ring
  simp_rw [hpt]
  rw [integral_add (hcos.const_mul _) (integrableOn_e_remB hX ht n), integral_const_mul]

theorem rnB_bound (hX : 1 < X) (ht : 0 < t) (n : ℕ) :
    |rnB X t n| ≤ 1 / Real.log X * (8 / (2 * (n : ℝ) + 1 / 2) ^ 2) := by
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
  have hL : 0 < Real.log X := Real.log_pos hX
  unfold rnB
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrableOn_bound (c := 1 / Real.log X * (4 / (2 * (n : ℝ) + 1 / 2))) hb) ?_).trans ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs]
    have := e_mul_bound (b := 2 * (n : ℝ) + 1 / 2) (C := 1 / Real.log X) (y := remB X t u) hb (by positivity) hu
      (abs_remB_le hX ht (le_of_lt hu))
    simpa [neg_add, neg_mul] using this
  · rw [integral_bound hb]
    apply le_of_eq
    field_simp
    ring

/-- Each `r_n(t) → 0` for the box: Riemann–Lebesgue on `½cos(tu)·min(u,L)/L`, and the `1/(tL)` term. -/
theorem rnB_tendsto (hX : 1 < X) (n : ℕ) : Tendsto (fun t => rnB X t n) atTop (𝓝 0) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hb : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
  set L := Real.log X with hLdef
  set e : ℝ → ℝ := fun u => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) with he
  have hexp : IntegrableOn e (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * (n : ℝ) + 1 / 2)) (by linarith) 0).const_mul 2
  have hec : Continuous e := by rw [he]; fun_prop
  -- the Riemann–Lebesgue part
  set f : ℝ → ℝ := Set.indicator (Set.Ioi 0) (fun u => e u * (1 / 2 * (min u L / L))) with hf
  have hfI : Integrable f := by
    rw [hf, integrable_indicator_iff measurableSet_Ioi]
    have := Integrable.bdd_mul (c := 1) hexp (f := fun u : ℝ => 1 / 2 * (min u L / L))
      ((by fun_prop : Continuous fun u : ℝ => 1 / 2 * (min u L / L)).aestronglyMeasurable.restrict)
      (by
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun u hu => ?_
        have hu0 : 0 ≤ u := le_of_lt hu
        have h0 : 0 ≤ min u L := le_min hu0 hL.le
        have h1 : min u L ≤ L := min_le_right _ _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : min u L / L ≤ 1 := (div_le_one hL).mpr h1
        linarith)
    exact this.congr (Filter.Eventually.of_forall fun u => by simp only; ring)
  have hRL := rl_cos hfI (c := 1) one_pos
  -- the squeezed part
  set D : ℝ → ℝ → ℝ := fun t u => (Real.sin (t * L) - Real.sin (t * (L - min u L))) / (2 * t * L) with hD
  have hDbd : ∀ t, 0 < t → ∀ u, |D t u| ≤ 1 / (t * L) := by
    intro t ht u
    simp only [hD]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t * L), div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := Real.abs_sin_le_one (t * L)
    have h2 := Real.abs_sin_le_one (t * (L - min u L))
    have h4 := abs_sub (Real.sin (t * L)) (Real.sin (t * (L - min u L)))
    have h3 : |Real.sin (t * L) - Real.sin (t * (L - min u L))| ≤ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h3 (le_of_lt (mul_pos ht hL))
    linarith
  have hDint : ∀ t, 0 < t → IntegrableOn (fun u => e u * D t u) (Set.Ioi 0) := by
    intro t ht
    have := Integrable.bdd_mul (c := 1 / (t * L)) hexp (f := fun u : ℝ => D t u)
      ((by simp only [hD]; fun_prop : Continuous fun u : ℝ => D t u).aestronglyMeasurable.restrict)
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hDbd t ht u)
    exact this.congr (Filter.Eventually.of_forall fun u => by simp only; ring)
  have hsq : Tendsto (fun t => ∫ u in Set.Ioi (0 : ℝ), e u * D t u) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => (2 / (2 * (n : ℝ) + 1 / 2)) / L / t) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
    have hbd := norm_integral_le_of_norm_le (hexp.const_mul (1 / (t * L)))
      (by
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun u _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by simp only [he]; positivity)]
        calc e u * |D t u| ≤ e u * (1 / (t * L)) := mul_le_mul_of_nonneg_left (hDbd t ht u) (by simp only [he]; positivity)
          _ = 1 / (t * L) * e u := by ring)
      (f := fun u => e u * D t u) (μ := volume.restrict (Set.Ioi 0))
    refine hbd.trans (le_of_eq ?_)
    rw [integral_const_mul, he, integral_const_mul, RH.Thesis.LevyEnergy.integral_exp_neg_Ioi _ hb]
    field_simp
  -- assemble for t > 0
  have hsum := hRL.add hsq
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hP1 : IntegrableOn (fun u => e u * (1 / 2 * (min u L / L)) * Real.cos (t * u)) (Set.Ioi 0) := by
    have := (hfI.mul_bdd (c := 1) (g := fun v : ℝ => Real.cos (1 * t * v)) (by fun_prop)
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).integrableOn
      (s := Set.Ioi 0)
    refine this.congr_fun (fun v hv => ?_) measurableSet_Ioi
    simp only [hf, Set.indicator_of_mem hv, one_mul]
  have hfc : (∫ v, f v * Real.cos (1 * t * v))
      = ∫ u in Set.Ioi (0 : ℝ), e u * (1 / 2 * (min u L / L)) * Real.cos (t * u) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Set.Ioi (0 : ℝ)
    · simp only [hf, Set.indicator_of_mem hv, one_mul]
    · simp only [hf, Set.indicator_of_notMem hv, zero_mul]
  rw [hfc, ← integral_add hP1 (hDint t ht)]
  unfold rnB
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [remB_eq hX ht.ne' (le_of_lt hu)]
  simp only [hD, he]
  ring

/-- **The archimedean half on Seth's exact window.** For `X > 1`, our archimedean term on his box wave is
`½ log(t/2π)` up to `o(1)` as `t → ∞`. -/
theorem arch_box_tendsto (hX : 1 < X) :
    Tendsto (fun t => (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform (boxWave X t) τ ^ 2 * archKernel τ)
      - 1 / 2 * Real.log (t / (2 * Real.pi))) atTop (𝓝 0) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  set C := 1 / Real.log X with hC
  have hT : Tendsto (fun t => ∑' n : ℕ, rnB X t n) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence (summable_bound C) (fun n => rnB_tendsto hX n)
      (by
        filter_upwards [eventually_gt_atTop 0] with t ht n
        rw [Real.norm_eq_abs]; exact rnB_bound hX ht n)
  rw [tsum_zero] at hT
  have hs0 : Tendsto (fun t => archKernel 0 * (Real.sin (t * Real.log X) / (2 * t * Real.log X))) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => Real.sin (t * Real.log X) / (2 * t * Real.log X)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ => (1 / (2 * Real.log X)) / t) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds tendsto_id
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t * Real.log X),
        div_le_div_iff₀ (by positivity) ht]
      have := Real.abs_sin_le_one (t * Real.log X)
      field_simp
      nlinarith
    simpa using h.const_mul (archKernel 0)
  have hk := (RH.BerryKeating.Density.archKernel_sub_log_tendsto).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hk
  have htot := (hs0.add hT).add hk
  rw [add_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hsumm : Summable (fun n : ℕ => rnB X t n) :=
    Summable.of_norm_bounded (summable_bound C) (fun n => by rw [Real.norm_eq_abs]; exact rnB_bound hX ht n)
  rw [arch_eq_levy_box hX ht.ne', sq_boxWave hX ht.ne']
  unfold levyEnergy
  simp_rw [levyTerm_split_box hX ht]
  rw [Summable.tsum_add ((summable_termK t).mul_left _) hsumm, tsum_mul_left,
    show archKernel t = archKernel 0 + ∑' n : ℕ, termK n t from archKernel_series t]
  ring

/-- The pole moment of his box wave dies at large height (Riemann–Lebesgue). -/
theorem poleMoment_boxWave_tendsto (X : ℝ) : Tendsto (fun t => poleMoment (boxWave X t)) atTop (𝓝 0) := by
  set f : ℝ → ℝ := Set.indicator (Set.Icc (-(Real.log X / 2)) (Real.log X / 2))
    (fun w => (Real.sqrt (Real.log X))⁻¹ * Real.exp (-w / 2)) with hf
  have hfI : Integrable f := by
    rw [hf]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous fun w : ℝ => (Real.sqrt (Real.log X))⁻¹ * Real.exp (-w / 2)).integrableOn_Icc)
  refine (rl_cos hfI (c := 1) one_pos).congr (fun t => ?_)
  unfold poleMoment
  rw [boxWave_eq_indicator]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Set.Icc (-(Real.log X / 2)) (Real.log X / 2)
  · simp only [hf, Set.indicator_of_mem hw, one_mul]; ring
  · simp only [hf, Set.indicator_of_notMem hw, zero_mul]

/-- The edge sum of the prime half dies at large height. -/
theorem edge_tendsto (hX : 1 < X) :
    Tendsto (fun t => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) *
      Real.sin (t * (Real.log X - Real.log n)) / (t * Real.log X)) atTop (𝓝 0) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have h := tendsto_finsetSum (Finset.Icc 1 ⌊X⌋₊) (fun n _ => by
    set c := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2)
    have hlim : Tendsto (fun t : ℝ => (|c| / Real.log X) / t) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_id
    refine squeeze_zero_norm' (f := fun t => c * Real.sin (t * (Real.log X - Real.log n)) / (t * Real.log X)) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t * Real.log X),
      div_le_div_iff₀ (by positivity) ht]
    have := Real.abs_sin_le_one (t * (Real.log X - Real.log n))
    have hc := abs_nonneg c
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left this hc])
  simpa using h

/-- **Seth's gate is our Weil form on his exact window.** For `X > 1`,
`weilForm X (boxWave X t) − (½ log(t/2π) − originalMangoldtGate X t) → 0` as `t → ∞`: his gate, his taper `1 − log n/log X`,
his constant `½ log(t/2π)`, read by our truncated Weil form on the box of width `log X` carrying `cos(t w)`. -/
theorem weilForm_box_tendsto (hX : 1 < X) :
    Tendsto (fun t => weilForm X (boxWave X t)
      - (1 / 2 * Real.log (t / (2 * Real.pi)) - DesertOctavian.originalMangoldtGate X t)) atTop (𝓝 0) := by
  have hA := arch_box_tendsto hX
  have hM := ((poleMoment_boxWave_tendsto X).pow 2).const_mul 2
  have hE := edge_tendsto hX
  have htot := (hM.add hA).sub hE
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 := two_primeComb_boxWave hX ht.ne'
  unfold weilForm
  linarith

end boxArch

/-! ## His desert bound where the sealed UV dominance reaches -/

section desert

open RH.Thesis

/-- `|G(X, t)| ≤ S_X = Σ_{n ≤ X} Λ(n)/√n`: his taper lies in `[0, 1]`. -/
lemma abs_gate_le {X : ℝ} (hX : 1 < X) (t : ℝ) :
    |DesertOctavian.originalMangoldtGate X t| ≤
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  unfold DesertOctavian.originalMangoldtGate
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : Finset.Icc 2 ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    have h := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  refine (Finset.sum_le_sum fun n hn => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)))
  have h := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast h.2) (Nat.floor_le (by linarith))
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogX : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
  have hr0 : 0 ≤ 1 - Real.log n / Real.log X := by
    rw [sub_nonneg, div_le_one hL]; exact hlogX
  have hr1 : 1 - Real.log n / Real.log X ≤ 1 := by
    have : 0 ≤ Real.log n / Real.log X := div_nonneg hlog0 hL.le
    linarith
  have hrp : (n : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
  unfold DesertTransfer.gateWeight
  rw [hrp, abs_mul, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_nonneg hr0]
  have hc := Real.abs_cos_le_one (t * Real.log n)
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n * (Real.sqrt n)⁻¹ :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc ArithmeticFunction.vonMangoldt n * (Real.sqrt n)⁻¹ * (1 - Real.log n / Real.log X) * |Real.cos (t * Real.log n)|
      ≤ ArithmeticFunction.vonMangoldt n * (Real.sqrt n)⁻¹ * 1 * 1 := by gcongr
    _ = ArithmeticFunction.vonMangoldt n / Real.sqrt n := by rw [div_eq_mul_inv]; ring

/-- **His desert bound, wherever the sealed UV dominance reaches.** For `X > 1` and `t ≥ 2π e^{1 + 2 S_X}`,
`G(X, t) ≤ ½ log(t/2π) + 17/(2t)` (`RH.Plans.DigammaFix.ArchLogSharp.uv_dominance_sharp`, `archKernel_le_log_sharp`). -/
theorem desert_bound_of_uv {X t : ℝ} (hX : 1 < X)
    (ht : 2 * Real.pi * Real.exp (1 + 2 * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) ≤ t) :
    DesertOctavian.originalMangoldtGate X t ≤ 1 / 2 * Real.log (t / (2 * Real.pi)) + 17 / (2 * t) := by
  set S := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have h1 := RH.Plans.DigammaFix.ArchLogSharp.uv_dominance_sharp hS0 (abs_gate_le hX t) ht
  have he : 1 ≤ Real.exp (1 + 2 * S) := Real.one_le_exp (by linarith)
  have h3 : 3 ≤ t := by nlinarith [Real.pi_gt_three]
  have h2 := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp h3
  have : 17 / t = 2 * (17 / (2 * t)) := by field_simp
  linarith

end desert

end RH.Connections.SethWindow

#print axioms RH.Connections.SethWindow.autocorr_boxWave
#print axioms RH.Connections.SethWindow.two_primeComb_boxWave
#print axioms RH.Connections.SethWindow.autocorr_boxWave_closed
#print axioms RH.Connections.SethWindow.autocorr_eq_spectral_even
#print axioms RH.Connections.SethWindow.integrableOn_cosTransform_boxWave_sq_arch
#print axioms RH.Connections.SethWindow.arch_eq_levy_of
#print axioms RH.Connections.SethWindow.arch_eq_levy_box
#print axioms RH.Connections.SethWindow.arch_box_tendsto
#print axioms RH.Connections.SethWindow.weilForm_box_tendsto
#print axioms RH.Connections.SethWindow.desert_bound_of_uv
