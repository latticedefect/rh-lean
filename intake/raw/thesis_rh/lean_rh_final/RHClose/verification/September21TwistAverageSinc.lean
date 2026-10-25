import RHClose.verification.September21TwistGramNonneg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Averaging the twist kills every off-diagonal term.

`twistKernel γ i j = cos (γ (Lᵢ − Lⱼ))`, and for `i ≠ j` the teeth have
distinct logs, so `Δ = Lᵢ − Lⱼ ≠ 0`. Then

    (1/T) ∫₀ᵀ cos (Δ γ) dγ = sin (Δ T) / (Δ T),   |·| ≤ 1/(|Δ| T) → 0,

while the diagonal is untouched because `twistKernel γ i i = 1`. So the
`γ`-average of the twisted Gram tends to its diagonal, and since `γ` enters
`finiteResidual_tendsto_cutoff` as a free sequence — one value per level —
a good `γ` may be chosen at each level.

This file proves the sinc identity and its decay. It does not yet assemble
the Gram average or prove `finiteResidual ≥ 0`.
-/

namespace RHClose.Verification.TwistAverageSinc

open intervalIntegral

/-- The exact integral of a scaled cosine. -/
theorem integral_cos_mul (Δ T : ℝ) (hΔ : Δ ≠ 0) :
    ∫ γ in (0:ℝ)..T, Real.cos (Δ * γ) = Real.sin (Δ * T) / Δ := by
  have hderiv : ∀ γ ∈ Set.uIcc (0:ℝ) T,
      HasDerivAt (fun x : ℝ => Real.sin (Δ * x) / Δ) (Real.cos (Δ * γ)) γ := by
    intro γ _
    have h1 : HasDerivAt (fun x : ℝ => Δ * x) Δ γ := by
      simpa using (hasDerivAt_id γ).const_mul Δ
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (Δ * x)) (Real.cos (Δ * γ) * Δ) γ := h1.sin
    have h3 := h2.div_const Δ
    have hsimp : Real.cos (Δ * γ) * Δ / Δ = Real.cos (Δ * γ) := by
      field_simp
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun γ : ℝ => Real.cos (Δ * γ)) MeasureTheory.volume 0 T :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **The sinc bound.** The averaged off-diagonal twist decays like `1/T`. -/
theorem abs_average_cos_le {Δ T : ℝ} (hΔ : Δ ≠ 0) (hT : 0 < T) :
    |(1 / T) * ∫ γ in (0:ℝ)..T, Real.cos (Δ * γ)| ≤ 1 / (|Δ| * T) := by
  rw [integral_cos_mul Δ T hΔ]
  have hΔpos : 0 < |Δ| := abs_pos.mpr hΔ
  have hsin : |Real.sin (Δ * T)| ≤ 1 := Real.abs_sin_le_one _
  have hrw : |(1 / T) * (Real.sin (Δ * T) / Δ)| =
      |Real.sin (Δ * T)| / (|Δ| * T) := by
    rw [abs_mul, abs_div, abs_div, abs_one, abs_of_pos hT]
    field_simp
  rw [hrw]
  gcongr

/-- The diagonal is untouched by the average: `cos (γ · 0) = 1`. -/
theorem average_cos_diagonal (T : ℝ) (hT : 0 < T) :
    (1 / T) * ∫ _γ in (0:ℝ)..T, Real.cos ((0 : ℝ) * _γ) = 1 := by
  simp [hT.ne']


/-! ## From the average to a good twist parameter -/

section Existence

variable {ι : Type*} [Fintype ι]

/-- The twisted Gram as a function of the twist parameter. -/
noncomputable def gram {κ : Type*} [Fintype κ]
    (w : ι → κ → ℝ) (L : ι → ℝ) (γ : ℝ) : ℝ :=
  ∑ i, ∑ j, Real.cos (γ * L i - γ * L j) * ∑ k, w i k * w j k

theorem gram_continuous {κ : Type*} [Fintype κ] (w : ι → κ → ℝ) (L : ι → ℝ) :
    Continuous (gram w L) := by
  unfold gram
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact ((Real.continuous_cos.comp
    (by fun_prop : Continuous fun γ : ℝ => γ * L i - γ * L j))).mul continuous_const

/-- **Some twist parameter attains at least the average.** The Gram is
continuous, so it has a maximum on `[0,T]`, and a maximum is at least the
mean. -/
theorem exists_gram_ge_average {κ : Type*} [Fintype κ]
    (w : ι → κ → ℝ) (L : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ γ ∈ Set.Icc (0:ℝ) T,
      (1 / T) * ∫ t in (0:ℝ)..T, gram w L t ≤ gram w L γ := by
  obtain ⟨γ, hγmem, hγmax⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_isMaxOn
      (Set.nonempty_Icc.mpr hT.le) (gram_continuous w L).continuousOn
  refine ⟨γ, hγmem, ?_⟩
  have hle : ∫ t in (0:ℝ)..T, gram w L t ≤ ∫ _t in (0:ℝ)..T, gram w L γ := by
    apply intervalIntegral.integral_mono_on hT.le
      ((gram_continuous w L).intervalIntegrable _ _)
      (intervalIntegrable_const)
    intro t ht
    exact hγmax ht
  rw [intervalIntegral.integral_const] at hle
  have hTne : T ≠ 0 := hT.ne'
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hT]
  simpa [smul_eq_mul, sub_zero, mul_comm] using hle


/-- The Gram integral splits entrywise. -/
theorem integral_gram_eq {κ : Type*} [Fintype κ]
    (w : ι → κ → ℝ) (L : ι → ℝ) (T : ℝ) :
    (∫ t in (0:ℝ)..T, gram w L t) =
      ∑ i, ∑ j, (∫ t in (0:ℝ)..T, Real.cos ((L i - L j) * t)) *
        (∑ k, w i k * w j k) := by
  unfold gram
  have hcongr : ∀ t : ℝ, ∀ i j : ι,
      Real.cos (t * L i - t * L j) * (∑ k, w i k * w j k) =
        Real.cos ((L i - L j) * t) * (∑ k, w i k * w j k) := by
    intro t i j
    congr 2
    ring
  rw [show (fun t : ℝ => ∑ i, ∑ j, Real.cos (t * L i - t * L j) * ∑ k, w i k * w j k)
      = (fun t : ℝ => ∑ i, ∑ j, Real.cos ((L i - L j) * t) * ∑ k, w i k * w j k) from by
    funext t
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcongr t i j]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · exact Finset.sum_congr rfl fun j _ => by
        rw [intervalIntegral.integral_mul_const]
    · intro j _
      exact ((Real.continuous_cos.comp
        (by fun_prop : Continuous fun t : ℝ => (L i - L j) * t)).mul
        continuous_const).intervalIntegrable _ _
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_finset_sum _ fun j _ =>
      ((Real.continuous_cos.comp
        (by fun_prop : Continuous fun t : ℝ => (L i - L j) * t)).mul
        continuous_const)


/-- The off-diagonal budget: one term per ordered pair of distinct teeth. -/
noncomputable def offBudget {κ : Type*} [Fintype κ] [DecidableEq ι]
    (w : ι → κ → ℝ) (L : ι → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, |∑ k, w i k * w j k| / |L i - L j|

/-- **The average is the diagonal up to `offBudget / T`.** -/
theorem abs_average_sub_diag_le {κ : Type*} [Fintype κ] [DecidableEq ι]
    (w : ι → κ → ℝ) (L : ι → ℝ) (hL : ∀ i j : ι, i ≠ j → L i ≠ L j)
    {T : ℝ} (hT : 0 < T) :
    |(1 / T) * (∫ t in (0:ℝ)..T, gram w L t) -
        ∑ i, ∑ k, w i k * w i k| ≤ offBudget w L / T := by
  rw [integral_gram_eq, Finset.mul_sum]
  have hsplit : ∀ i : ι,
      (1 / T) * ∑ j, (∫ t in (0:ℝ)..T, Real.cos ((L i - L j) * t)) *
          (∑ k, w i k * w j k)
        = (∑ k, w i k * w i k) +
          ∑ j ∈ Finset.univ.erase i,
            ((1 / T) * ∫ t in (0:ℝ)..T, Real.cos ((L i - L j) * t)) *
              (∑ k, w i k * w j k) := by
    intro i
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [sub_self]
      have : (∫ t in (0:ℝ)..T, Real.cos ((0 : ℝ) * t)) = T := by
        simp
      rw [this]
      field_simp
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  rw [add_sub_cancel_left]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [offBudget, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have hne : L i - L j ≠ 0 :=
    sub_ne_zero.mpr (hL i j ((Finset.ne_of_mem_erase hj).symm))
  rw [abs_mul]
  have hb := abs_average_cos_le hne hT
  have hnn : 0 ≤ |∑ k, w i k * w j k| := abs_nonneg _
  calc |(1 / T) * ∫ t in (0:ℝ)..T, Real.cos ((L i - L j) * t)| *
        |∑ k, w i k * w j k|
      ≤ (1 / (|L i - L j| * T)) * |∑ k, w i k * w j k| := by
        exact mul_le_mul_of_nonneg_right hb hnn
    _ = |∑ k, w i k * w j k| / |L i - L j| / T := by
        field_simp

/-- **A twist parameter recovering the diagonal to any tolerance.** -/
theorem exists_gram_ge_diag_sub {κ : Type*} [Fintype κ] [DecidableEq ι]
    (w : ι → κ → ℝ) (L : ι → ℝ) (hL : ∀ i j : ι, i ≠ j → L i ≠ L j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, (∑ i, ∑ k, w i k * w i k) - ε ≤ gram w L γ := by
  have hBnn : 0 ≤ offBudget w L := by
    unfold offBudget
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨T, hT1, hT2⟩ : ∃ T : ℝ, 0 < T ∧ offBudget w L / T ≤ ε := by
    refine ⟨(offBudget w L + 1) / ε, by positivity, ?_⟩
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < offBudget w L + 1)]
    nlinarith [hε.le, hBnn]
  obtain ⟨γ, _, hγ⟩ := exists_gram_ge_average w L hT1
  have hb := abs_average_sub_diag_le w L hL hT1
  have := (abs_le.mp hb).1
  refine ⟨γ, ?_⟩
  linarith

end Existence

end RHClose.Verification.TwistAverageSinc

#print axioms RHClose.Verification.TwistAverageSinc.integral_cos_mul
#print axioms RHClose.Verification.TwistAverageSinc.average_cos_diagonal
#print axioms RHClose.Verification.TwistAverageSinc.gram_continuous
#print axioms RHClose.Verification.TwistAverageSinc.exists_gram_ge_average
#print axioms RHClose.Verification.TwistAverageSinc.integral_gram_eq
#print axioms RHClose.Verification.TwistAverageSinc.abs_average_sub_diag_le
#print axioms RHClose.Verification.TwistAverageSinc.exists_gram_ge_diag_sub
