import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import Vendor.P2M.Theorems.Thm_Bochner_bochner_L1_case
import Vendor.P2M.Theorems.Thm_Bochner_fourierTransform_integrable
import Vendor.P2M.Theorems.Thm_Bochner_fejerDamp_isPositiveDefinite
import Vendor.P2M.Theorems.Thm_Bochner_exists_measure_of_tendsto_charFun
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Bochner_bochner_theorem -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "BochnerGoal" -- rule WRAP: the root namespaces the file works in stay open

open MeasureTheory Complex Bochner
open scoped ENNReal

namespace BochnerGoal

/-- The Fejér damping factor, real-valued. -/
noncomputable def damp (T : ℝ) (u : ℝ) : ℝ := max (1 - |u| / T) 0

/-- `f` damped by the Fejér factor: continuous, compactly supported, still positive-definite. -/
noncomputable def damped (f : ℝ → ℂ) (T : ℝ) : ℝ → ℂ :=
  fun u => ((damp T u : ℝ) : ℂ) * f u

lemma damp_continuous {T : ℝ} (hT : 0 < T) : Continuous (damp T) := by
  unfold damp; fun_prop

lemma damp_zero {T : ℝ} (hT : 0 < T) : damp T 0 = 1 := by
  unfold damp; simp

lemma damp_eq_zero {T u : ℝ} (hT : 0 < T) (hu : T ≤ |u|) : damp T u = 0 := by
  unfold damp
  refine max_eq_right ?_
  rw [sub_nonpos, le_div_iff₀ hT]
  linarith

lemma damped_continuous {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    Continuous (damped f T) := by
  unfold damped
  exact (Complex.continuous_ofReal.comp (damp_continuous hT)).mul hf

lemma damped_zero {f : ℝ → ℂ} (hf0 : f 0 = 1) {T : ℝ} (hT : 0 < T) : damped f T 0 = 1 := by
  unfold damped
  rw [damp_zero hT, hf0]
  norm_num

lemma damped_hasCompactSupport {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (damped f T) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun u hu => ?_
  have : T ≤ |u| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · exact le_trans (by linarith) (neg_le_abs u)
    · exact le_trans h.le (le_abs_self u)
  unfold damped
  rw [damp_eq_zero hT this]
  norm_num

lemma damped_integrable {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    Integrable (damped f T) volume :=
  (damped_continuous hf hT).integrable_of_hasCompactSupport (damped_hasCompactSupport hT)

lemma damped_pd {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) {T : ℝ} (hT : 0 < T) :
    IsPositiveDefinite (damped f T) :=
  Bochner.fejerDamp_isPositiveDefinite f hf_pd T hT


/-- The density supplied by the `L¹` case, applied to the damped function. -/
noncomputable def tau (f : ℝ → ℂ) (T : ℝ) : ℝ → ℝ := Bochner.fourierTransform (damped f T)

/-- The probability measure with that density. -/
noncomputable def nu (f : ℝ → ℂ) (T : ℝ) : Measure ℝ :=
  volume.withDensity (fun ξ => ENNReal.ofReal (tau f T ξ))

section
variable {f : ℝ → ℂ} (hf : Continuous f) (hpd : IsPositiveDefinite f) (hf0 : f 0 = 1)
  {T : ℝ} (hT : 0 < T)

include hf hpd hf0 hT in
lemma L1facts :
    Continuous (tau f T) ∧ (∀ ξ : ℝ, 0 ≤ tau f T ξ) ∧ (∫ ξ : ℝ, tau f T ξ) = 1 ∧
      (∀ x : ℝ, damped f T x =
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (tau f T ξ : ℂ)) :=
  Bochner.bochner_L1_case (damped f T) (damped_continuous hf hT) (damped_integrable hf hT)
    (damped_pd hpd hT) (damped_zero hf0 hT)

include hf hpd hT in
lemma tau_integrable : Integrable (tau f T) volume :=
  Bochner.fourierTransform_integrable (damped f T) (damped_continuous hf hT)
    (damped_integrable hf hT) (damped_pd hpd hT)

include hf hpd hf0 hT in
lemma nu_isProbabilityMeasure : IsProbabilityMeasure (nu f T) := by
  obtain ⟨hcont, hnn, hint1, _⟩ := L1facts hf hpd hf0 hT
  constructor
  rw [nu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tau_integrable hf hpd hT)
      (Filter.Eventually.of_forall hnn), hint1]
  norm_num

include hf hpd hf0 hT in
lemma charFun_nu (t : ℝ) : charFun (nu f T) t = damped f T (t / (2 * Real.pi)) := by
  obtain ⟨hcont, hnn, _, hinv⟩ := L1facts hf hpd hf0 hT
  have hmeas : Measurable (fun ξ : ℝ => ENNReal.ofReal (tau f T ξ)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  rw [charFun_apply_real, nu,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun ξ => ENNReal.ofReal_lt_top)]
  rw [hinv (t / (2 * Real.pi))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnn ξ), Complex.real_smul, mul_comm]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end


/-- The damping disappears in the limit. -/
lemma damped_tendsto {f : ℝ → ℂ} (x : ℝ) :
    Filter.Tendsto (fun n : ℕ => damped f ((n : ℝ) + 1) x) Filter.atTop (nhds (f x)) := by
  have hd : Filter.Tendsto (fun n : ℕ => |x| / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |x|)
  have h1 : Filter.Tendsto (fun n : ℕ => 1 - |x| / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using hd.const_sub 1
  have hcm : Continuous fun t : ℝ => max t (0:ℝ) := continuous_id.max continuous_const
  have hm : Filter.Tendsto (fun n : ℕ => damp ((n : ℝ) + 1) x) Filter.atTop (nhds 1) := by
    have hcomp := hcm.continuousAt.tendsto.comp h1
    simpa [damp, Function.comp_def] using hcomp
  have := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul_const (f x)
  simpa [damped, Function.comp_def] using this

end BochnerGoal

open BochnerGoal

theorem solution (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_pd : IsPositiveDefinite f) (hf0 : f 0 = 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ x : ℝ, f x = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂ν := by
  have hpi : (0:ℝ) < 2 * Real.pi := by positivity
  set μ : ℕ → Measure ℝ := fun n => nu f ((n : ℝ) + 1) with hμdef
  have hTn : ∀ n : ℕ, (0:ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hprob : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => nu_isProbabilityMeasure hf_cont hf_pd hf0 (hTn n)
  set g : ℝ → ℂ := fun t => f (t / (2 * Real.pi)) with hgdef
  have hgc : ContinuousAt g 0 := (hf_cont.comp (continuous_id.div_const _)).continuousAt
  have hlim : ∀ t : ℝ, Filter.Tendsto (fun n => charFun (μ n) t) Filter.atTop (nhds (g t)) := by
    intro t
    have hrw : ∀ n : ℕ, charFun (μ n) t = damped f ((n : ℝ) + 1) (t / (2 * Real.pi)) :=
      fun n => charFun_nu hf_cont hf_pd hf0 (hTn n) t
    simpa [hrw, hgdef] using damped_tendsto (f := f) (t / (2 * Real.pi))
  obtain ⟨ν, hνprob, hν⟩ :=
    Bochner.exists_measure_of_tendsto_charFun μ hprob g hgc hlim
  refine ⟨ν, hνprob, fun x => ?_⟩
  have hx := hν (2 * Real.pi * x)
  rw [charFun_apply_real] at hx
  rw [hgdef] at hx
  simp only at hx
  have hsimp : 2 * Real.pi * x / (2 * Real.pi) = x := by
    field_simp
  rw [hsimp] at hx
  rw [← hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  push_cast
  ring_nf
