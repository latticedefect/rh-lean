import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Real.ConjExponents
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Photon-free positivity up to `x = 1.4` without the prolate machinery (Connes-Consani section 3 trick, Fourier-side bathtub)

Consolidated scratch file (series for `archKernel`, step-function bathtub, the `Q = -d^2/dw^2 + 1/4` reduction, and a Plancherel excerpt
from `base/BaseCase.lean`).  Not built; not in the repository's lake roots; checked with the lean-lsp tools only.

Main results (standard kernel foundations only: propext, Classical.choice, Quot.sound):
* `exists_Qpre`          photon-free window `g` = `h/4 - h''` for a window `h` of the same level (CC section 3, Lemma 3, in our coordinates)
* `poleMoment_Q`         conversely `Q h` is photon-free
* `cosTransform_Q`       `ĝ = (τ² + 1/4) ĥ`
* `archKernel_zero_gt`, `archKernel_ge_partial`   certified lower bounds for `k`
* `step_bathtub`         the abstract bathtub inequality
* `photonFree_le_seven_fifths`   photon-free positivity at every level `1 < x ≤ 7/5` (no `ĝ(0) = 0` needed)
-/

namespace RH.Thesis.CC

section arch
open RH.Thesis


/-- The `n`-th Lorentzian tail `1/(n+¼) − (n+¼)/((n+¼)² + (τ/2)²)`. -/
noncomputable def termK (n : ℕ) (τ : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1 / 4) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)

theorem termK_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ termK n τ := by
  unfold termK
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hp]
  nlinarith [sq_nonneg (τ / 2)]

lemma re_inv_tail (τ : ℝ) (n : ℕ) :
    ((1 / 4 + (τ : ℂ) / 2 * Complex.I + n)⁻¹).re
      = ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  have hre : (1 / 4 + (τ : ℂ) / 2 * Complex.I + n).re = (n : ℝ) + 1 / 4 := by simp; ring
  have him : (1 / 4 + (τ : ℂ) / 2 * Complex.I + n).im = τ / 2 := by simp
  rw [hre, him]
  ring

lemma hasSum_arch (τ : ℝ) :
    HasSum (fun n : ℕ => (1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2))
      (archKernel τ + Real.log Real.pi + Real.eulerMascheroniConstant) := by
  have hz : 0 < (1 / 4 + (τ : ℂ) / 2 * Complex.I).re := by simp
  have h := RH.DigammaSeries.hasSum_digamma_of_re_pos hz
  have h2 := Complex.hasSum_re h
  have e : (fun n : ℕ => ((((n : ℂ) + 1)⁻¹ - (1 / 4 + (τ : ℂ) / 2 * Complex.I + n)⁻¹)).re)
      = fun n : ℕ => (1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by
    funext n
    rw [Complex.sub_re, re_inv_tail τ n]
    congr 1
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  rw [e] at h2
  convert h2 using 1
  simp [archKernel]


lemma hasSum_termK (τ : ℝ) : HasSum (fun n : ℕ => termK n τ) (archKernel τ - archKernel 0) := by
  have h := (hasSum_arch τ).sub (hasSum_arch 0)
  have e : (fun n : ℕ => ((1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2))
      - ((1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2)))
      = fun n : ℕ => termK n τ := by
    funext n
    have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
    unfold termK
    have : ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2) = 1 / ((n : ℝ) + 1 / 4) := by
      field_simp; simp
    rw [this]; ring
  rw [e] at h
  have e2 : archKernel τ - archKernel 0
      = (archKernel τ + Real.log Real.pi + Real.eulerMascheroniConstant)
        - (archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant) := by ring
  rw [e2]; exact h

/-- **A rigorous lower bound for the archimedean kernel from a finite head of the series.** -/
theorem archKernel_ge_partial (τ : ℝ) (N : ℕ) :
    archKernel 0 + ∑ n ∈ Finset.range N, termK n τ ≤ archKernel τ := by
  have := sum_le_hasSum (Finset.range N) (fun i _ => termK_nonneg i τ) (hasSum_termK τ)
  linarith

/-- `k(σ) ≥ k(0) + head` for all `σ ≥ τ`. -/
theorem archKernel_ge_of_le {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : τ ≤ σ) (N : ℕ) :
    archKernel 0 + ∑ n ∈ Finset.range N, termK n τ ≤ archKernel σ :=
  (archKernel_ge_partial τ N).trans (RH.Thesis.Golden.archKernel_mono hτ hσ)


/-- The terms of the series for `k(0)`. -/
noncomputable def t0 (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 4)

lemma hasSum_t0 : HasSum t0 (archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant) := by
  have h := hasSum_arch 0
  have e : (fun n : ℕ => (1 / ((n : ℝ) + 1)) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2)) = t0 := by
    funext n
    have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
    unfold t0
    have : ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2) = 1 / ((n : ℝ) + 1 / 4) := by
      field_simp; simp
    rw [this]
  rw [e] at h; exact h

lemma t0_ge (M : ℕ) (hM : 1 ≤ M) :
    -(3 / 4 : ℝ) * (1 / ((M : ℝ) - 1 / 8) - 1 / ((M : ℝ) + 1 - 1 / 8)) ≤ t0 M := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold t0
  have h1 : (0 : ℝ) < (M : ℝ) - 1 / 8 := by linarith
  have h2 : (0 : ℝ) < (M : ℝ) + 1 - 1 / 8 := by linarith
  have h3 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have h4 : (0 : ℝ) < (M : ℝ) + 1 / 4 := by linarith
  have eR : 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1 / 4) = -(3 / 4) / (((M : ℝ) + 1) * ((M : ℝ) + 1 / 4)) := by
    field_simp; ring
  have eL : -(3 / 4 : ℝ) * (1 / ((M : ℝ) - 1 / 8) - 1 / ((M : ℝ) + 1 - 1 / 8))
      = -(3 / 4) / (((M : ℝ) - 1 / 8) * ((M : ℝ) + 7 / 8)) := by
    have e : (M : ℝ) + 1 - 1 / 8 = (M : ℝ) + 7 / 8 := by ring
    have h5 : (0 : ℝ) < (M : ℝ) + 7 / 8 := by linarith
    rw [e]
    have h1' : (M : ℝ) - 1 / 8 ≠ 0 := h1.ne'
    have h5' : (M : ℝ) + 7 / 8 ≠ 0 := h5.ne'
    rw [div_sub_div _ _ h1' h5']
    have e3 : (1 : ℝ) * ((M : ℝ) + 7 / 8) - ((M : ℝ) - 1 / 8) * 1 = 1 := by ring
    rw [e3]
    ring
  rw [eR, eL, neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith


lemma sum_t0_ge (N : ℕ) (hN : 1 ≤ N) (M : ℕ) (hM : N ≤ M) :
    ∑ n ∈ Finset.range N, t0 n - (3 / 4 : ℝ) * (1 / ((N : ℝ) - 1 / 8) - 1 / ((M : ℝ) - 1 / 8))
      ≤ ∑ n ∈ Finset.range M, t0 n := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have h := t0_ge M (le_trans hN hNM)
    rw [Finset.sum_range_succ]
    push_cast at *
    nlinarith [h, ih]

/-- **Lower bound for `k(0)`**: `k(0) + log π + γ ≥ Σ_{n<N} t0 n − (3/4)/(N − 1/8)`. -/
theorem archKernel_zero_ge (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, t0 n - (3 / 4 : ℝ) / ((N : ℝ) - 1 / 8)
      ≤ archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant := by
  have hT := hasSum_t0.tendsto_sum_nat
  apply ge_of_tendsto hT
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  have := sum_t0_ge N hN M hM
  have hMp : (0 : ℝ) < (M : ℝ) - 1 / 8 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast le_trans hN hM
    linarith
  have : 0 ≤ (3 / 4 : ℝ) * (1 / ((M : ℝ) - 1 / 8)) := by positivity
  have e : (3 / 4 : ℝ) / ((N : ℝ) - 1 / 8) = (3 / 4 : ℝ) * (1 / ((N : ℝ) - 1 / 8)) := by ring
  rw [e]
  nlinarith


theorem log_pi_lt : Real.log Real.pi < 1.1558 := by
  have hlogpi_le : Real.log Real.pi ≤ Real.pi / Real.exp 1 := by
    have hx : (0 : ℝ) < Real.pi / Real.exp 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div Real.pi_ne_zero (Real.exp_ne_zero 1), Real.log_exp] at h1
    linarith
  have hpiU : Real.pi < 3.141593 := Real.pi_lt_d6
  have heL : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hratio : Real.pi / Real.exp 1 < 1.1558 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [hpiU, heL, Real.pi_pos]
  exact lt_of_le_of_lt hlogpi_le hratio

/-- `k(0) > −5.49` (the exact value is `−γ − π/2 − 3 log 2 − log π ≈ −5.3722`). -/
theorem archKernel_zero_gt : (-5.49 : ℝ) < archKernel 0 := by
  have h := archKernel_zero_ge 40 (by norm_num)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ := log_pi_lt
  have hS : (-3.64 : ℝ) ≤ ∑ n ∈ Finset.range 40, t0 n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t0]
    norm_num
  norm_num at h
  linarith


end arch

section bath
open MeasureTheory Set


/-- **Step-function bathtub inequality.** `0 ≤ e ≤ E`; `W ≥ φ j` on the `j`-th cell `((jδ), ((j+1)δ)]`
(`j < J`), `W ≥ φ J` beyond `Jδ`, and `φ j ≤ φ J`.  Then
`∫ W e ≥ φ J ∫ e − E δ Σ_{j<J} (φ J − φ j)`. -/
theorem step_bathtub {W e : ℝ → ℝ} {E δ : ℝ} (hδ : 0 < δ) (J : ℕ) (φ : ℕ → ℝ)
    (he0 : ∀ τ, 0 ≤ e τ) (heE : ∀ τ, e τ ≤ E)
    (hint : IntegrableOn e (Ioi 0)) (hWe : IntegrableOn (fun τ => W τ * e τ) (Ioi 0))
    (hφ : ∀ j < J, ∀ τ ∈ Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), φ j ≤ W τ)
    (hφJ : ∀ τ, (J : ℝ) * δ < τ → φ J ≤ W τ)
    (hmono : ∀ j < J, φ j ≤ φ J) :
    φ J * (∫ τ in Ioi 0, e τ) - E * δ * ∑ j ∈ Finset.range J, (φ J - φ j)
      ≤ ∫ τ in Ioi 0, W τ * e τ := by
  set c := φ J with hc
  set F : ℝ → ℝ := fun τ => (W τ - c) * e τ with hF
  have hFi : IntegrableOn F (Ioi 0) := by
    have : F = fun τ => W τ * e τ - c * e τ := by funext τ; simp only [hF]; ring
    rw [this]; exact hWe.sub (hint.const_mul c)
  have hsplit : ∫ τ in Ioi 0, W τ * e τ = (∫ τ in Ioi 0, F τ) + c * ∫ τ in Ioi 0, e τ := by
    have : (fun τ => W τ * e τ) = fun τ => F τ + c * e τ := by funext τ; simp only [hF]; ring
    rw [this, integral_add hFi (hint.const_mul c), integral_const_mul]
  -- cells
  have hcell : ∀ j < J, (φ j - c) * E * δ ≤ ∫ τ in Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), F τ := by
    intro j hj
    have hsub : Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) ⊆ Ioi 0 := by
      intro τ hτ
      have : (0 : ℝ) ≤ (j : ℝ) * δ := by positivity
      exact lt_of_le_of_lt this hτ.1
    have hFj : IntegrableOn F (Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) := hFi.mono_set hsub
    have hlen : volume.real (Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) = δ := by
      rw [Measure.real, Real.volume_Ioc]
      rw [ENNReal.toReal_ofReal (by nlinarith)]
      ring
    have := setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) hFj measurableSet_Ioc
      (f := fun _ => (φ j - c) * E) (g := F) (fun τ hτ => by
        have h1 := hφ j hj τ hτ
        have h2 := he0 τ
        have h3 := heE τ
        have h4 : φ j - c ≤ 0 := by linarith [hmono j hj]
        simp only [hF]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2, mul_nonneg (neg_nonneg.mpr h4) (sub_nonneg.mpr h3)])
    rw [setIntegral_const, hlen, smul_eq_mul] at this
    linarith
  -- induction over cells
  have hind : ∀ m ≤ J, -(E * δ * ∑ j ∈ Finset.range m, (c - φ j)) ≤ ∫ τ in Ioc 0 ((m : ℝ) * δ), F τ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hmJ : m < J := by omega
      have hu : Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δ) = Ioc 0 ((m : ℝ) * δ) ∪ Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
        have h1 : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
        have h2 : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by nlinarith
        rw [Set.Ioc_union_Ioc_eq_Ioc h1 h2]
        push_cast; rfl
      have hd : Disjoint (Ioc (0 : ℝ) ((m : ℝ) * δ)) (Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hs1 : Ioc (0 : ℝ) ((m : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => hτ.1
      have hs2 : Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) ⊆ Ioi 0 := fun τ hτ =>
        lt_of_le_of_lt (by positivity) hτ.1
      rw [hu, setIntegral_union hd measurableSet_Ioc (hFi.mono_set hs1) (hFi.mono_set hs2), Finset.sum_range_succ]
      have := hcell m hmJ
      nlinarith [ih', this]
  have hJ := hind J le_rfl
  have hu : Ioi (0 : ℝ) = Ioc 0 ((J : ℝ) * δ) ∪ Ioi ((J : ℝ) * δ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (J : ℝ) * δ)).symm
  have hd : Disjoint (Ioc (0 : ℝ) ((J : ℝ) * δ)) (Ioi ((J : ℝ) * δ)) := Set.Ioc_disjoint_Ioi le_rfl
  have hs1 : Ioc (0 : ℝ) ((J : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => hτ.1
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) * δ := by positivity
  have hs2 : Ioi ((J : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => lt_of_le_of_lt hJ0 hτ
  have htail : 0 ≤ ∫ τ in Ioi ((J : ℝ) * δ), F τ := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro τ hτ
    simp only [hF]
    exact mul_nonneg (sub_nonneg.mpr (hφJ τ hτ)) (he0 τ)
  have htot : ∫ τ in Ioi 0, F τ = (∫ τ in Ioc 0 ((J : ℝ) * δ), F τ) + ∫ τ in Ioi ((J : ℝ) * δ), F τ := by
    conv_lhs => rw [hu]
    exact setIntegral_union hd measurableSet_Ioi (hFi.mono_set hs1) (hFi.mono_set hs2)
  have hfin : c * (∫ τ in Ioi 0, e τ) - E * δ * ∑ j ∈ Finset.range J, (c - φ j)
      ≤ (∫ τ in Ioi 0, F τ) + c * ∫ τ in Ioi 0, e τ := by
    rw [htot]
    linarith [hJ, htail]
  rw [hsplit]
  exact hfin


end bath

section qred
open RH.Thesis MeasureTheory Real


lemma window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · linarith [neg_le_abs w]
  · linarith [le_abs_self w]

lemma integrable_mul_cont {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun w => g w * f w) :=
  (hg.smooth.continuous.mul hf).integrable_of_hasCompactSupport ((window_hasCompactSupport hg).mul_right)

/-- `A(w) = ∫_{-a}^{w} e^{s/2} g(s) ds`. -/
noncomputable def Aint (g : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ s in (-a)..w, Real.exp (s / 2) * g s
/-- `B(w) = ∫_{w}^{a} e^{-s/2} g(s) ds`. -/
noncomputable def Bint (g : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ s in w..a, Real.exp (-s / 2) * g s
/-- The compactly supported solution of `-h'' + h/4 = g`. -/
noncomputable def hsol (g : ℝ → ℝ) (a w : ℝ) : ℝ :=
  Real.exp (-w / 2) * Aint g a w + Real.exp (w / 2) * Bint g a w

variable {g : ℝ → ℝ} {a : ℝ}

lemma hasDerivAt_Aint (hg : Continuous g) (w : ℝ) :
    HasDerivAt (Aint g a) (Real.exp (w / 2) * g w) w := by
  unfold Aint
  have hc : Continuous (fun s => Real.exp (s / 2) * g s) := by fun_prop
  exact hc.integral_hasStrictDerivAt (-a) w |>.hasDerivAt

lemma hasDerivAt_Bint (hg : Continuous g) (w : ℝ) :
    HasDerivAt (Bint g a) (-(Real.exp (-w / 2) * g w)) w := by
  have hc : Continuous (fun s => Real.exp (-s / 2) * g s) := by fun_prop
  have h := (hc.integral_hasStrictDerivAt a w).hasDerivAt.neg
  have e : Bint g a = fun w => -∫ s in a..w, Real.exp (-s / 2) * g s := by
    funext w; unfold Bint; rw [intervalIntegral.integral_symm]
  rw [e]; exact h

lemma hasDerivAt_hsol (hg : Continuous g) (w : ℝ) :
    HasDerivAt (hsol g a) ((1 / 2) * (Real.exp (w / 2) * Bint g a w - Real.exp (-w / 2) * Aint g a w)) w := by
  have h1 : HasDerivAt (fun w => Real.exp (-w / 2)) (Real.exp (-w / 2) * (-1 / 2)) w := by
    have := (((hasDerivAt_id w).neg).div_const 2).exp
    simpa using this
  have h2 : HasDerivAt (fun w => Real.exp (w / 2)) (Real.exp (w / 2) * (1 / 2)) w := by
    have := (((hasDerivAt_id w)).div_const 2).exp
    simpa using this
  have := (h1.mul (hasDerivAt_Aint (a := a) hg w)).add (h2.mul (hasDerivAt_Bint (a := a) hg w))
  have e1 : Real.exp (-w / 2) * Real.exp (w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e2 : Real.exp (w / 2) * Real.exp (-w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  refine (this.congr_deriv ?_)
  linear_combination (g w) * e1 - (g w) * e2

lemma hasDerivAt_d1 (hg : Continuous g) (w : ℝ) :
    HasDerivAt (fun w => (1 / 2) * (Real.exp (w / 2) * Bint g a w - Real.exp (-w / 2) * Aint g a w))
      (hsol g a w / 4 - g w) w := by
  have h1 : HasDerivAt (fun w => Real.exp (-w / 2)) (Real.exp (-w / 2) * (-1 / 2)) w := by
    have := (((hasDerivAt_id w).neg).div_const 2).exp
    simpa using this
  have h2 : HasDerivAt (fun w => Real.exp (w / 2)) (Real.exp (w / 2) * (1 / 2)) w := by
    have := (((hasDerivAt_id w)).div_const 2).exp
    simpa using this
  have := ((h2.mul (hasDerivAt_Bint (a := a) hg w)).sub (h1.mul (hasDerivAt_Aint (a := a) hg w))).const_mul (1 / 2 : ℝ)
  have e1 : Real.exp (-w / 2) * Real.exp (w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e2 : Real.exp (w / 2) * Real.exp (-w / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  refine (this.congr_deriv ?_)
  unfold hsol
  linear_combination (-(g w) / 2) * e1 + (-(g w) / 2) * e2

lemma contDiff_of_hasDerivAt {f F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hd : ∀ w, HasDerivAt f (F w) w) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun w => (hd w).differentiableAt, ?_⟩
  have : deriv f = F := funext fun w => (hd w).deriv
  rw [this]; exact hF

lemma contDiff_Aint (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (Aint g a) :=
  contDiff_of_hasDerivAt (F := fun w => Real.exp (w / 2) * g w)
    (ContDiff.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2)) hg)
    (hasDerivAt_Aint hg.continuous)

lemma contDiff_Bint (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (Bint g a) :=
  contDiff_of_hasDerivAt (F := fun w => -(Real.exp (-w / 2) * g w))
    (ContDiff.neg (ContDiff.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)) hg))
    (hasDerivAt_Bint hg.continuous)

lemma contDiff_hsol (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (hsol g a) := by
  unfold hsol
  exact ContDiff.add
    (ContDiff.mul (Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)) (contDiff_Aint hg))
    (ContDiff.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2)) (contDiff_Bint hg))

lemma intervalIntegral_zero_of_Ioo {F : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hF : ∀ s ∈ Set.Ioo u v, F s = 0) : ∫ s in u..v, F s = 0 := by
  rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hF

lemma integral_interval_eq_full {F : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hF : ∀ s, a ≤ |s| → F s = 0) :
    ∫ s in (-a)..a, F s = ∫ s, F s := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply hF
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hs
  rcases hs with h | h
  · linarith [neg_abs_le s]
  · linarith [le_abs_self s]

section window
variable {x : ℝ}

lemma window_zero_of_le (hx : 1 < x) (hg : IsWindow x g) {s : ℝ} (hs : Real.log x / 2 ≤ |s|) : g s = 0 := by
  set a := Real.log x / 2 with ha
  have hcl : IsClosed {w | g w = 0} := isClosed_eq hg.smooth.continuous continuous_const
  have hsub : Set.Ioi a ⊆ {w | g w = 0} := fun w hw => by
    apply hg.support
    have : a < w := hw
    rw [abs_of_pos (by have := Real.log_pos hx; linarith)]; exact this
  have hcl' := closure_minimal hsub hcl
  rw [closure_Ioi] at hcl'
  have hga : g a = 0 := hcl' (Set.mem_Ici.mpr le_rfl)
  rcases lt_or_eq_of_le hs with h | h
  · exact hg.support s h
  · rcases abs_choice s with e | e
    · rw [e] at h; rw [← h]; exact hga
    · rw [e] at h
      have : s = -a := by linarith
      rw [this, hg.even]; exact hga

lemma full_A (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∫ s in (-(Real.log x / 2))..(Real.log x / 2), Real.exp (s / 2) * g s = 0 := by
  have ha : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; positivity
  rw [integral_interval_eq_full ha (fun s hs => by rw [window_zero_of_le hx hg hs]; simp)]
  have h1 : poleMoment g = ∫ w, g w * Real.exp (w / 2) := by
    unfold poleMoment
    rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even]; congr 1; congr 1; ring
  rw [hM] at h1
  rw [h1]; congr 1; funext w; ring

lemma full_B (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∫ s in (-(Real.log x / 2))..(Real.log x / 2), Real.exp (-s / 2) * g s = 0 := by
  have ha : 0 ≤ Real.log x / 2 := by have := Real.log_pos hx; positivity
  rw [integral_interval_eq_full ha (fun s hs => by rw [window_zero_of_le hx hg hs]; simp)]
  have : (fun s => Real.exp (-s / 2) * g s) = fun s => g s * Real.exp (-s / 2) := by
    funext s; ring
  rw [this]; exact hM

lemma hsol_support (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) (w : ℝ)
    (hw : Real.log x / 2 < |w|) : hsol g (Real.log x / 2) w = 0 := by
  set a := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by have := Real.log_pos hx; positivity
  have hAz : ∀ s, a < |s| → Real.exp (s / 2) * g s = 0 := fun s hs => by rw [hg.support s hs]; simp
  have hBz : ∀ s, a < |s| → Real.exp (-s / 2) * g s = 0 := fun s hs => by rw [hg.support s hs]; simp
  have hfA := full_A hx hg hM
  have hfB := full_B hx hg hM
  have hAint : IntervalIntegrable (fun s => Real.exp (s / 2) * g s) volume (-a) a := by
    apply Continuous.intervalIntegrable; have := hg.smooth.continuous; fun_prop
  have hBint : IntervalIntegrable (fun s => Real.exp (-s / 2) * g s) volume (-a) a := by
    apply Continuous.intervalIntegrable; have := hg.smooth.continuous; fun_prop
  rcases lt_abs.mp hw with hw | hw
  · -- w > a
    have hA : Aint g a w = 0 := by
      unfold Aint
      have hc : Continuous (fun s => Real.exp (s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) a) (hc.intervalIntegrable a w), hfA, zero_add]
      apply intervalIntegral_zero_of_Ioo hw.le
      intro s hs; apply hAz; rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
    have hB : Bint g a w = 0 := by
      unfold Bint
      have hc : Continuous (fun s => Real.exp (-s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
      rw [intervalIntegral.integral_symm, intervalIntegral_zero_of_Ioo hw.le, neg_zero]
      intro s hs; apply hBz; rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
    unfold hsol; rw [hA, hB]; simp
  · -- w < -a
    have hc1 : Continuous (fun s => Real.exp (s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
    have hc2 : Continuous (fun s => Real.exp (-s / 2) * g s) := by have := hg.smooth.continuous; fun_prop
    have hA : Aint g a w = 0 := by
      unfold Aint
      rw [intervalIntegral.integral_symm, intervalIntegral_zero_of_Ioo (by linarith), neg_zero]
      intro s hs; apply hAz; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
    have hB : Bint g a w = 0 := by
      unfold Bint
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable w (-a)) (hc2.intervalIntegrable (-a) a), hfB, add_zero]
      apply intervalIntegral_zero_of_Ioo (by linarith)
      intro s hs; apply hBz; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
    unfold hsol; rw [hA, hB]; simp

lemma hsol_even (hg : IsWindow x g) (a w : ℝ) : hsol g a (-w) = hsol g a w := by
  have hA : Aint g a (-w) = Bint g a w := by
    unfold Aint Bint
    have := intervalIntegral.integral_comp_neg (a := w) (b := a) (fun s => Real.exp (s / 2) * g s)
    simp only [hg.even] at this
    rw [← this]
  have hB : Bint g a (-w) = Aint g a w := by
    unfold Aint Bint
    have := intervalIntegral.integral_comp_neg (a := -a) (b := w) (fun s => Real.exp (-s / 2) * g s)
    simp only [hg.even] at this
    simp only [neg_neg] at this
    exact this.symm
  unfold hsol
  rw [hA, hB]
  have e : -(-w) / 2 = w / 2 := by ring
  have e' : -w / 2 = -w / 2 := rfl
  rw [e]; ring_nf

end window


section ibp

lemma deriv_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) : ContDiff ℝ (⊤ : ℕ∞) (deriv u) :=
  (contDiff_infty_iff_deriv.mp hu).2

lemma ibp_cos {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) (τ : ℝ) :
    ∫ w, deriv u w * Real.cos (τ * w) = τ * ∫ w, u w * Real.sin (τ * w) := by
  have hu' := deriv_contDiff hu
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt
  have hv : ∀ x, HasDerivAt (fun w => Real.cos (τ * w)) (-(τ * Real.sin (τ * x))) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul τ).cos
    simpa [mul_comm] using this
  have hI1 : Integrable (u * fun w => -(τ * Real.sin (τ * w))) := by
    have : Continuous (u * fun w => -(τ * Real.sin (τ * w))) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have hI2 : Integrable (deriv u * fun w => Real.cos (τ * w)) := by
    have : Continuous (deriv u * fun w => Real.cos (τ * w)) := hu'.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport ((hc.deriv).mul_right)
  have hI3 : Integrable (u * fun w => Real.cos (τ * w)) := by
    have : Continuous (u * fun w => Real.cos (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := fun w => Real.cos (τ * w))
    (u' := deriv u) (v' := fun w => -(τ * Real.sin (τ * w))) (fun x _ => hd x) (fun x _ => hv x) hI1 hI2 hI3
  have h2 : ∫ w, u w * -(τ * Real.sin (τ * w)) = -(τ * ∫ w, u w * Real.sin (τ * w)) := by
    rw [← integral_const_mul, ← integral_neg]; congr 1; funext w; ring
  rw [h2] at this
  linarith

lemma ibp_sin {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) (τ : ℝ) :
    ∫ w, deriv u w * Real.sin (τ * w) = -(τ * ∫ w, u w * Real.cos (τ * w)) := by
  have hu' := deriv_contDiff hu
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt
  have hv : ∀ x, HasDerivAt (fun w => Real.sin (τ * w)) (τ * Real.cos (τ * x)) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul τ).sin
    simpa [mul_comm] using this
  have hI1 : Integrable (u * fun w => τ * Real.cos (τ * w)) := by
    have : Continuous (u * fun w => τ * Real.cos (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have hI2 : Integrable (deriv u * fun w => Real.sin (τ * w)) := by
    have : Continuous (deriv u * fun w => Real.sin (τ * w)) := hu'.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport ((hc.deriv).mul_right)
  have hI3 : Integrable (u * fun w => Real.sin (τ * w)) := by
    have : Continuous (u * fun w => Real.sin (τ * w)) := hu.continuous.mul (by fun_prop)
    exact this.integrable_of_hasCompactSupport (hc.mul_right)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := fun w => Real.sin (τ * w))
    (u' := deriv u) (v' := fun w => τ * Real.cos (τ * w)) (fun x _ => hd x) (fun x _ => hv x) hI1 hI2 hI3
  have h2 : ∫ w, u w * (τ * Real.cos (τ * w)) = τ * ∫ w, u w * Real.cos (τ * w) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  rw [h2] at this
  linarith

/-- **`ĝ = (τ² + ¼) ĥ` for `g = h/4 − h''`.** -/
theorem cosTransform_Q {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) (τ : ℝ) :
    cosTransform (fun w => h w / 4 - deriv (deriv h) w) τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
  have hh' := deriv_contDiff hh
  have hc' : HasCompactSupport (deriv h) := hc.deriv
  have e1 := ibp_cos hh' hc' τ
  have e2 := ibp_sin hh hc τ
  unfold cosTransform
  have i1 : Integrable (fun w => h w * Real.cos (τ * w)) :=
    (hh.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hc.mul_right)
  have hc'' : HasCompactSupport (deriv (deriv h)) := hc'.deriv
  have i2 : Integrable (fun w => deriv (deriv h) w * Real.cos (τ * w)) :=
    ((deriv_contDiff hh').continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hc''.mul_right)
  have : (fun w => (h w / 4 - deriv (deriv h) w) * Real.cos (τ * w))
      = fun w => (1 / 4) * (h w * Real.cos (τ * w)) - deriv (deriv h) w * Real.cos (τ * w) := by
    funext w; ring
  rw [this, integral_sub (i1.const_mul _) i2, integral_const_mul, e1, e2]
  ring

end ibp


/-- **Every photon-free window is `Q h` for a window `h` of the same level**:
`g = h/4 − h''` with `IsWindow x h` (CC §3 Lemma 3 in our coordinates; `Q = −d²/dw² + ¼`). -/
theorem exists_Qpre {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∃ h : ℝ → ℝ, IsWindow x h ∧ ∀ w, g w = h w / 4 - deriv (deriv h) w := by
  refine ⟨hsol g (Real.log x / 2), ⟨contDiff_hsol hg.smooth, hsol_even hg _, hsol_support hx hg hM⟩, ?_⟩
  intro w
  have hd : deriv (hsol g (Real.log x / 2)) = fun w => (1 / 2) * (Real.exp (w / 2) * Bint g (Real.log x / 2) w
      - Real.exp (-w / 2) * Aint g (Real.log x / 2) w) :=
    funext fun w => (hasDerivAt_hsol hg.smooth.continuous w).deriv
  rw [hd, (hasDerivAt_d1 hg.smooth.continuous w).deriv]
  ring

/-- Conversely `Q h` is photon-free for every compactly supported smooth `h`. -/
theorem poleMoment_Q {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    poleMoment (fun w => h w / 4 - deriv (deriv h) w) = 0 := by
  have ibp_exp : ∀ {u : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      ∫ w, deriv u w * Real.exp (-w / 2) = (1 / 2) * ∫ w, u w * Real.exp (-w / 2) := by
    intro u hu hcu
    have hu' := deriv_contDiff hu
    have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
      ((contDiff_infty_iff_deriv.mp hu).1 x).hasDerivAt
    have hv : ∀ x, HasDerivAt (fun w => Real.exp (-w / 2)) (-(1 / 2) * Real.exp (-x / 2)) x := by
      intro x
      have h' : HasDerivAt (fun w => Real.exp (-w / 2)) (Real.exp (-x / 2) * (-1 / 2)) x :=
        (((hasDerivAt_id x).neg).div_const 2).exp
      exact h'.congr_deriv (by ring)
    have hI1 : Integrable (u * fun w => -(1 / 2) * Real.exp (-w / 2)) := by
      have : Continuous (u * fun w => -(1 / 2) * Real.exp (-w / 2)) := hu.continuous.mul (by fun_prop)
      exact this.integrable_of_hasCompactSupport (hcu.mul_right)
    have hI2 : Integrable (deriv u * fun w => Real.exp (-w / 2)) := by
      have : Continuous (deriv u * fun w => Real.exp (-w / 2)) := hu'.continuous.mul (by fun_prop)
      exact this.integrable_of_hasCompactSupport ((hcu.deriv).mul_right)
    have hI3 : Integrable (u * fun w => Real.exp (-w / 2)) := by
      have : Continuous (u * fun w => Real.exp (-w / 2)) := hu.continuous.mul (by fun_prop)
      exact this.integrable_of_hasCompactSupport (hcu.mul_right)
    have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (v := fun w => Real.exp (-w / 2))
      (u' := deriv u) (v' := fun w => -(1 / 2) * Real.exp (-w / 2)) (fun x _ => hd x) (fun x _ => hv x)
      hI1 hI2 hI3
    have h2 : ∫ w, u w * (-(1 / 2) * Real.exp (-w / 2)) = -(1 / 2) * ∫ w, u w * Real.exp (-w / 2) := by
      rw [← integral_const_mul]; congr 1; funext w; ring
    rw [h2] at this
    linarith
  have hh' := deriv_contDiff hh
  have hc' : HasCompactSupport (deriv h) := hc.deriv
  have e1 := ibp_exp hh' hc'
  have e2 := ibp_exp hh hc
  have hc'' : HasCompactSupport (deriv (deriv h)) := hc'.deriv
  have i1 : Integrable (fun w => h w * Real.exp (-w / 2)) :=
    (hh.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hc.mul_right)
  have i2 : Integrable (fun w => deriv (deriv h) w * Real.exp (-w / 2)) :=
    ((deriv_contDiff hh').continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (hc''.mul_right)
  unfold poleMoment
  have : (fun w => (h w / 4 - deriv (deriv h) w) * Real.exp (-w / 2))
      = fun w => (1 / 4) * (h w * Real.exp (-w / 2)) - deriv (deriv h) w * Real.exp (-w / 2) := by
    funext w; ring
  rw [this, integral_sub (i1.const_mul _) i2, integral_const_mul, e1, e2]
  ring



section basecase
open RH.Thesis MeasureTheory Real
lemma integral_sin_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (c : ℝ) :
    ∫ w, g w * Real.sin (c * w) = 0 := by
  have h : ∫ w, g w * Real.sin (c * w) = ∫ w, -(g w * Real.sin (c * w)) := by
    conv_lhs => rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even, mul_neg, Real.sin_neg, mul_neg]
  rw [integral_neg] at h
  linarith

lemma fourier_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ξ : ℝ) :
    FourierTransform.fourier (fun w => (g w : ℂ)) ξ = ((cosTransform g (2 * π * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hfun : (fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • (g v : ℂ))
      = fun v => ((g v * Real.cos (2 * π * ξ * v) : ℝ) : ℂ)
          + ((-(g v * Real.sin (2 * π * ξ * v)) : ℝ) : ℂ) * Complex.I := by
    funext v
    rw [smul_eq_mul, Complex.exp_mul_I]
    push_cast
    rw [show (-2 * (π : ℂ) * v * ξ) = -(2 * π * ξ * v) by ring, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfun, integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_neg, integral_sin_window hg]
  · simp [cosTransform]
  · exact (integrable_mul_cont hg (f := fun v => Real.cos (2 * π * ξ * v)) (by fun_prop)).ofReal
  · exact ((integrable_mul_cont hg (f := fun v => Real.sin (2 * π * ξ * v)) (by fun_prop)).neg.ofReal).mul_const _

lemma cosTransform_abs (g : ℝ → ℝ) (τ : ℝ) : cosTransform g |τ| = cosTransform g τ := by
  rcases abs_choice τ with h | h <;> rw [h]
  unfold cosTransform
  congr 1; funext w
  rw [neg_mul, Real.cos_neg]

/-- The window as a Schwartz function and its Fourier square in our normalisation. -/
lemma fourier_sq_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    (∃ S : SchwartzMap ℝ ℂ, ⇑S = fun w => (g w : ℂ)) ∧
    (fun ξ : ℝ => ‖FourierTransform.fourier (fun w => (g w : ℂ)) ξ‖ ^ 2)
      = fun ξ => cosTransform g (2 * π * ξ) ^ 2 := by
  have hcs : HasCompactSupport (fun w => (g w : ℂ)) :=
    (window_hasCompactSupport hg).comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w => (g w : ℂ)) := Complex.ofRealCLM.contDiff.comp hg.smooth
  refine ⟨⟨hcs.toSchwartzMap hsm, rfl⟩, ?_⟩
  funext ξ
  rw [fourier_window hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `ĝ²` is integrable. -/
lemma integrable_cosTransform_sq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun τ => cosTransform g τ ^ 2) := by
  obtain ⟨⟨S, hS⟩, hL⟩ := fourier_sq_window hg
  have hF : Integrable (fun ξ => ‖FourierTransform.fourier S ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (FourierTransform.fourier S).continuous.aestronglyMeasurable).mp
      ((FourierTransform.fourier S).memLp 2)
  rw [SchwartzMap.fourier_coe, hS, hL] at hF
  have h2 := hF.comp_mul_left' (R := (2 * π)⁻¹) (by positivity)
  refine h2.congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only
  congr 2
  field_simp

/-- **Plancherel in the window normalisation**: `∫₀^∞ ĝ(τ)² dτ = π ∫ g²`. -/
theorem plancherel_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 = π * ∫ w, g w ^ 2 := by
  obtain ⟨⟨S, hS⟩, hL⟩ := fourier_sq_window hg
  have hP := SchwartzMap.integral_norm_sq_fourier S
  rw [SchwartzMap.fourier_coe, hS] at hP
  have hR : (fun w : ℝ => ‖(g w : ℂ)‖ ^ 2) = fun w => g w ^ 2 := by
    funext w; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hL, hR, Measure.integral_comp_mul_left (fun τ => cosTransform g τ ^ 2) (2 * π)] at hP
  have h2 : ∫ τ, cosTransform g τ ^ 2 = 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
    rw [← integral_comp_abs]
    simp_rw [cosTransform_abs]
  rw [h2, smul_eq_mul, abs_of_pos (by positivity)] at hP
  field_simp at hP
  linarith [hP, Real.pi_pos]

/-- Cauchy–Schwarz on the support: `(∫|g|)² ≤ log x · ∫ g²`. -/
lemma sq_integral_abs_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x) :
    (∫ w, |g w|) ^ 2 ≤ Real.log x * ∫ w, g w ^ 2 := by
  set a := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by have := Real.log_pos hx; positivity
  set S := Set.Icc (-a) a
  set h : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hcont : Continuous (fun w => |g w|) := hg.smooth.continuous.abs
  have hcs : HasCompactSupport (fun w => |g w|) := by
    show HasCompactSupport ((fun t : ℝ => |t|) ∘ g)
    exact (window_hasCompactSupport hg).comp_left abs_zero
  have hgm : MemLp (fun w => |g w|) (ENNReal.ofReal 2) volume := hcont.memLp_of_hasCompactSupport hcs
  have hhm : MemLp h (ENNReal.ofReal 2) volume :=
    memLp_indicator_const _ measurableSet_Icc (1 : ℝ) (Or.inr (by simp))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun w => abs_nonneg (g w)))
    (Filter.Eventually.of_forall (fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)) hgm hhm
  have e1 : (fun w => |g w| * h w) = fun w => |g w| := by
    funext w
    by_cases hw : w ∈ S
    · simp [h, hw]
    · have : a < |w| := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hw
        rcases hw with h1 | h1
        · linarith [neg_abs_le w]
        · linarith [le_abs_self w]
      simp [h, hw, hg.support w this]
  have e2 : (fun w => |g w| ^ (2 : ℝ)) = fun w => g w ^ 2 := by
    funext w; rw [Real.rpow_two, sq_abs]
  have e3 : ∫ w, h w ^ (2 : ℝ) = Real.log x := by
    have : (fun w => h w ^ (2 : ℝ)) = h := by
      funext w; by_cases hw : w ∈ S <;> simp [h, hw]
    rw [this, integral_indicator_const _ measurableSet_Icc]
    simp
    rw [max_eq_left (by linarith), ha]
    ring
  rw [e1, e2, e3] at hH
  have hG : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hL : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hI : 0 ≤ ∫ w, |g w| := integral_nonneg (fun w => abs_nonneg _)
  calc (∫ w, |g w|) ^ 2 ≤ ((∫ w, g w ^ 2) ^ (1 / (2:ℝ)) * Real.log x ^ (1 / (2:ℝ))) ^ 2 :=
        pow_le_pow_left₀ hI hH 2
    _ = Real.log x * ∫ w, g w ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.log x ^ _), ← Real.rpow_mul hG,
          ← Real.rpow_mul hL]
        norm_num
        ring
end basecase


section nodes
open RH.Thesis

/-- Rounded-down lower bounds for `k(j/2)`, `j = 0..18`. -/
noncomputable def kappa : ℕ → ℝ
  | 0 => -5.49 | 1 => -3.45 | 2 => -2.144 | 3 => -1.6 | 4 => -1.28 | 5 => -1.049
  | 6 => -0.864 | 7 => -0.709 | 8 => -0.575 | 9 => -0.457 | 10 => -0.352 | 11 => -0.257
  | 12 => -0.171 | 13 => -0.091 | 14 => -0.018 | 15 => 0.05 | 16 => 0.114 | 17 => 0.173
  | 18 => 0.229
  | _ => 0

/-- `kappa j ≤ k(j/2)` for `j ≤ 18` (head of the series, 30 terms, plus `k(0) > −5.49`). -/
theorem kappa_le (j : ℕ) (hj : j ≤ 18) : kappa j ≤ archKernel ((j : ℝ) / 2) := by
  have h0 := archKernel_zero_gt
  have h1 := archKernel_ge_partial ((j : ℝ) / 2) 30
  have key : kappa j ≤ -5.49 + ∑ n ∈ Finset.range 30, termK n ((j : ℝ) / 2) := by
    interval_cases j <;>
      (simp only [kappa, Finset.sum_range_succ, Finset.sum_range_zero, termK]; norm_num)
  linarith

/-- The step values. -/
noncomputable def phis (j : ℕ) : ℝ :=
  if kappa j < 0 then ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * kappa j
  else (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 * kappa j

/-- `phis j` bounds `(τ² + ¼)² k(τ)` from below on the cell `[j/2, (j+1)/2]`. -/
theorem cell_lower {j : ℕ} (hj : j ≤ 18) {τ : ℝ} (h1 : (j : ℝ) / 2 ≤ τ) (h2 : τ ≤ ((j : ℝ) + 1) / 2) :
    phis j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have ht : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
  have hk : kappa j ≤ archKernel τ :=
    (kappa_le j hj).trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  unfold phis
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ (((j : ℝ) + 1) / 2) ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ (((j : ℝ) + 1) / 2) ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * kappa j ≤ (τ ^ 2 + 1 / 4) ^ 2 * kappa j := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk (by positivity)
  · have hP : (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : ((j : ℝ) / 2) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : ((j : ℝ) / 2) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk (not_lt.mp hneg) (by positivity)

/-- Beyond `τ = 9` the integrand weight is at least `phis 18`. -/
theorem tail_lower {τ : ℝ} (h : (9 : ℝ) < τ) : phis 18 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk : kappa 18 ≤ archKernel τ := by
    have := kappa_le 18 le_rfl
    refine this.trans (RH.Thesis.Golden.archKernel_mono (by norm_num) ?_)
    norm_num; linarith
  have hκ : (0 : ℝ) ≤ kappa 18 := by simp only [kappa]; norm_num
  have hP : (((18 : ℕ) : ℝ) / 2) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by
    have : (((18 : ℕ) : ℝ) / 2) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2
    linarith
  have hneg : ¬ kappa 18 < 0 := not_lt.mpr hκ
  unfold phis
  rw [if_neg hneg]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) hk hκ (by positivity)

/-- The numerical certificate: `phis 18 · π ≥ 0.337 · ½ · Σ_{j<18} (phis 18 − phis j)` with `π ≥ 3.14`. -/
theorem numeric_cert : (0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j) ≤ phis 18 * 3.14 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phis, kappa]
  norm_num

theorem phis_le : ∀ j < 18, phis j ≤ phis 18 := by
  intro j hj
  interval_cases j <;> (simp only [phis, kappa]; norm_num)

end nodes


section main
open RH.Thesis MeasureTheory Real Set

lemma abs_cosTransform_le {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w, |h w| := by
  have hI : Integrable (fun w => h w * Real.cos (τ * w)) :=
    integrable_mul_cont hh (f := fun w => Real.cos (τ * w)) (by fun_prop)
  have hhI : Integrable h := hh.smooth.continuous.integrable_of_hasCompactSupport (window_hasCompactSupport hh)
  calc |cosTransform h τ| = |∫ w, h w * Real.cos (τ * w)| := rfl
    _ ≤ ∫ w, |h w * Real.cos (τ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |h w| := by
        apply integral_mono hI.abs hhI.abs
        intro w
        simp only
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **The Fourier-side bathtub**: for a window `h` at level `log x ≤ 0.337`,
`∫₀^∞ ((τ²+¼) ĥ(τ))² k(τ) dτ ≥ 0`. -/
theorem arch_nonneg_Q {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hx : 1 < x) (hlog : Real.log x ≤ 0.337) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  set M := ∫ w, h w ^ 2 with hM
  have hM0 : 0 ≤ M := integral_nonneg (fun w => sq_nonneg _)
  have hsq := integrable_cosTransform_sq hh
  have heE : ∀ τ, cosTransform h τ ^ 2 ≤ 0.337 * M := by
    intro τ
    have h1 := abs_cosTransform_le hh τ
    have h2 := sq_integral_abs_le hh hx
    have h3 : 0 ≤ ∫ w, |h w| := integral_nonneg (fun w => abs_nonneg _)
    calc cosTransform h τ ^ 2 = |cosTransform h τ| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ w, |h w|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ Real.log x * M := h2
      _ ≤ 0.337 * M := mul_le_mul_of_nonneg_right hlog hM0
  have hbath := step_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (E := 0.337 * M) (δ := 1 / 2) (by norm_num) 18 phis
    (fun τ => sq_nonneg _) heE hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (by
      intro j hj τ hτ
      apply cell_lower (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail_lower
      push_cast at hτ; linarith)
    phis_le
  rw [plancherel_window hh] at hbath
  have hcert := numeric_cert
  have hφ18 : 0 ≤ phis 18 := by simp only [phis, kappa]; norm_num
  have hπ : (3.14 : ℝ) ≤ π := Real.pi_gt_d2.le
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hbath
  have : 0.337 * M * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j)
      = M * ((0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j)) := by ring
  rw [this]
  have h4 : M * ((0.337 : ℝ) * (1 / 2) * ∑ j ∈ Finset.range 18, (phis 18 - phis j)) ≤ M * (phis 18 * 3.14) :=
    mul_le_mul_of_nonneg_left hcert hM0
  nlinarith [mul_le_mul_of_nonneg_left hπ (mul_nonneg hφ18 hM0)]

end main


section final
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

lemma primeComb_eq_zero_of_lt_two {x : ℝ} (hx : 1 < x) (hx2 : x < 2) (g : ℝ → ℝ) : primeComb x g = 0 := by
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; norm_num; constructor <;> linarith
  simp [primeComb, hf, ArithmeticFunction.vonMangoldt_apply_one]

lemma lt_two_of_log_le {x : ℝ} (hx : 1 < x) (hlog : Real.log x ≤ 0.337) : x < 2 := by
  have h1 : x ≤ Real.exp (1 / 2) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; linarith
  have h2 : Real.exp (1 / 2) < 2 := by
    have := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- **Photon-free positivity at every level `1 < x` with `log x ≤ 0.337` (so `x ≤ 1.4`).**
No `ĝ(0) = 0` hypothesis, no prolate/Sonin input: `g = Q h`, then the Fourier-side bathtub. -/
theorem photonFree_upto_1_4 {x : ℝ} (hx : 1 < x) (hlog : Real.log x ≤ 0.337) {g : ℝ → ℝ}
    (hg : IsWindow x g) (hM : poleMoment g = 0) : 0 ≤ weilForm x g := by
  obtain ⟨h, hh, hgh⟩ := exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q hh hx hlog
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  unfold weilForm
  rw [hM, primeComb_eq_zero_of_lt_two hx (lt_two_of_log_le hx hlog), e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith


lemma log_le_of_le_seven_fifths {x : ℝ} (hx : 1 < x) (hx' : x ≤ 7 / 5) : Real.log x ≤ 0.337 := by
  have h7 : Real.log (7 / 5 : ℝ) ≤ 0.337 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (0.337 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h ⊢
    linarith
  exact (Real.log_le_log (by linarith) hx').trans h7

/-- **Replacement for `photonFree_base`'s `x₀ - 1 < e^{-340}`**: photon-free positivity on all of `(1, 7/5]`. -/
theorem photonFree_le_seven_fifths : ∀ x : ℝ, 1 < x → x ≤ 7 / 5 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g :=
  fun x hx hx' g hg hM => photonFree_upto_1_4 hx (log_le_of_le_seven_fifths hx hx') hg hM

end final


section tight
open RH.Thesis

theorem euler_lt : Real.eulerMascheroniConstant < 0.5851 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  have hl : (64 : ℝ) = 2 ^ 6 := by norm_num
  have hlog : Real.log 64 = 6 * Real.log 2 := by rw [hl, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have hH : ((harmonic 64 : ℚ) : ℝ) < 47439 / 10000 := by
    have h' : (harmonic 64 : ℚ) < 47439 / 10000 := by
      simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have h'' := (Rat.cast_lt (K := ℝ)).mpr h'
    push_cast at h''
    exact h''
  unfold Real.eulerMascheroniSeq' at h
  simp only [if_neg (by norm_num : (64 : ℕ) ≠ 0)] at h
  push_cast at h
  rw [hlog] at h
  norm_num at h2 ⊢
  linarith

theorem log_pi_lt2 : Real.log Real.pi < 1.1448 := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := (0.1448 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [Nat.factorial] at h2
  have h3 : Real.exp 1.1448 = Real.exp 1 * Real.exp 0.1448 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have h4 := Real.pi_lt_d4
  nlinarith [Real.exp_pos 0.1448, Real.exp_pos 1]

/-- `k(0) > −5.39` (true value `−5.3722`). -/
theorem archKernel_zero_gt2 : (-5.39 : ℝ) < archKernel 0 := by
  have h := archKernel_zero_ge 100 (by norm_num)
  have hγ := euler_lt
  have hπ := log_pi_lt2
  have hS : (-3.6428 : ℝ) ≤ ∑ n ∈ Finset.range 100, t0 n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t0]
    norm_num
  norm_num at h
  linarith

end tight


section cumulative
open MeasureTheory Set

/-- **Cumulative (band-limited) bathtub inequality.**  `e ≥ 0`, `∫₀^∞ e = T`; `W ≥ φ j` on the cell
`(jδ, (j+1)δ]` for `j < J`, `W ≥ φ J` beyond `Jδ`; and the cumulative band bounds
`∫_{(0, jδ]} e ≤ θ j · T` (`1 ≤ j ≤ J`).  Then
`∫ W e ≥ φ J · T + Σ_{i<J} min(0, φ i − φ (i+1)) · θ (i+1) · T`. -/
theorem cumulative_bathtub {W e : ℝ → ℝ} {δ T : ℝ} (hδ : 0 < δ) (J : ℕ) (φ θ : ℕ → ℝ)
    (he0 : ∀ τ, 0 ≤ e τ) (hint : IntegrableOn e (Ioi 0)) (hWe : IntegrableOn (fun τ => W τ * e τ) (Ioi 0))
    (hT : ∫ τ in Ioi 0, e τ = T)
    (hφ : ∀ j < J, ∀ τ ∈ Ioc ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), φ j ≤ W τ)
    (hφJ : ∀ τ, (J : ℝ) * δ < τ → φ J ≤ W τ)
    (hband : ∀ j, 1 ≤ j → j ≤ J → ∫ τ in Ioc 0 ((j : ℝ) * δ), e τ ≤ θ j * T) :
    φ J * T + (∑ i ∈ Finset.range J, min 0 (φ i - φ (i + 1)) * θ (i + 1)) * T
      ≤ ∫ τ in Ioi 0, W τ * e τ := by
  set F : ℕ → ℝ := fun m => ∫ τ in Ioc 0 ((m : ℝ) * δ), e τ with hF
  have hsub : ∀ m : ℕ, Ioc (0 : ℝ) ((m : ℝ) * δ) ⊆ Ioi 0 := fun m τ hτ => hτ.1
  have hcellsub : ∀ m : ℕ, Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) ⊆ Ioi 0 := fun m τ hτ =>
    lt_of_le_of_lt (by positivity) hτ.1
  have hunion : ∀ m : ℕ, Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * δ)
      = Ioc 0 ((m : ℝ) * δ) ∪ Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) := by
    intro m
    have h1 : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
    have h2 : (m : ℝ) * δ ≤ ((m : ℝ) + 1) * δ := by nlinarith
    rw [Set.Ioc_union_Ioc_eq_Ioc h1 h2]
    push_cast; rfl
  have hdisj : ∀ m : ℕ, Disjoint (Ioc (0 : ℝ) ((m : ℝ) * δ)) (Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)) :=
    fun m => Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hF0 : F 0 = 0 := by simp [hF]
  have hFnn : ∀ m, 0 ≤ F m := fun m => setIntegral_nonneg measurableSet_Ioc (fun τ _ => he0 τ)
  have hFsucc : ∀ m : ℕ, F (m + 1) = F m + ∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), e τ := by
    intro m
    simp only [hF]
    rw [hunion m, setIntegral_union (hdisj m) measurableSet_Ioc (hint.mono_set (hsub m))
      (hint.mono_set (hcellsub m))]
  -- Abel induction
  have hind : ∀ m ≤ J, ∑ i ∈ Finset.range m, (φ i - φ (i + 1)) * F (i + 1)
      ≤ (∫ τ in Ioc 0 ((m : ℝ) * δ), W τ * e τ) - φ m * F m := by
    intro m
    induction m with
    | zero => intro _; simp [hF0]
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hmJ : m < J := by omega
      have hcell : φ m * (∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), e τ)
          ≤ ∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), W τ * e τ := by
        rw [← integral_const_mul]
        apply setIntegral_mono_on ((hint.mono_set (hcellsub m)).const_mul _) (hWe.mono_set (hcellsub m))
          measurableSet_Ioc
        intro τ hτ
        exact mul_le_mul_of_nonneg_right (hφ m hmJ τ hτ) (he0 τ) |>.trans_eq' (by ring)
      have hsplit : (∫ τ in Ioc 0 (((m + 1 : ℕ) : ℝ) * δ), W τ * e τ)
          = (∫ τ in Ioc 0 ((m : ℝ) * δ), W τ * e τ)
            + ∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), W τ * e τ := by
        rw [hunion m, setIntegral_union (hdisj m) measurableSet_Ioc (hWe.mono_set (hsub m))
          (hWe.mono_set (hcellsub m))]
      rw [hsplit, Finset.sum_range_succ]
      have hFs := hFsucc m
      have e : φ m * F (m + 1) = φ m * F m + φ m * (∫ τ in Ioc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ), e τ) := by
        rw [hFs]; ring
      have e' : (φ m - φ (m + 1)) * F (m + 1) = φ m * F (m + 1) - φ (m + 1) * F (m + 1) := by ring
      linarith [ih', hcell, e, e']
  have hJ := hind J le_rfl
  have hu : Ioi (0 : ℝ) = Ioc 0 ((J : ℝ) * δ) ∪ Ioi ((J : ℝ) * δ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (J : ℝ) * δ)).symm
  have hd : Disjoint (Ioc (0 : ℝ) ((J : ℝ) * δ)) (Ioi ((J : ℝ) * δ)) := Set.Ioc_disjoint_Ioi le_rfl
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) * δ := by positivity
  have hs2 : Ioi ((J : ℝ) * δ) ⊆ Ioi 0 := fun τ hτ => lt_of_le_of_lt hJ0 hτ
  have htotW : (∫ τ in Ioi 0, W τ * e τ)
      = (∫ τ in Ioc 0 ((J : ℝ) * δ), W τ * e τ) + ∫ τ in Ioi ((J : ℝ) * δ), W τ * e τ := by
    conv_lhs => rw [hu]
    exact setIntegral_union hd measurableSet_Ioi (hWe.mono_set (hsub J)) (hWe.mono_set hs2)
  have htote : T = F J + ∫ τ in Ioi ((J : ℝ) * δ), e τ := by
    rw [← hT]
    conv_lhs => rw [hu]
    exact setIntegral_union hd measurableSet_Ioi (hint.mono_set (hsub J)) (hint.mono_set hs2)
  have htail : φ J * (∫ τ in Ioi ((J : ℝ) * δ), e τ) ≤ ∫ τ in Ioi ((J : ℝ) * δ), W τ * e τ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hint.mono_set hs2).const_mul _) (hWe.mono_set hs2) measurableSet_Ioi
    intro τ hτ
    exact (mul_le_mul_of_nonneg_right (hφJ τ hτ) (he0 τ)).trans_eq' (by ring)
  -- bound the Abel sum from below
  have hsum : (∑ i ∈ Finset.range J, min 0 (φ i - φ (i + 1)) * θ (i + 1)) * T
      ≤ ∑ i ∈ Finset.range J, (φ i - φ (i + 1)) * F (i + 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hiJ : i + 1 ≤ J := Finset.mem_range.mp hi
    have hb : F (i + 1) ≤ θ (i + 1) * T := hband (i + 1) (by omega) hiJ
    have hnn := hFnn (i + 1)
    rcases le_total 0 (φ i - φ (i + 1)) with hd0 | hd0
    · rw [min_eq_left hd0]
      nlinarith [mul_nonneg hd0 hnn, mul_nonneg hd0 (sub_nonneg.mpr hb)]
    · rw [min_eq_right hd0]
      nlinarith [mul_nonneg (neg_nonneg.mpr hd0) (sub_nonneg.mpr hb)]
  have e2 : φ J * T = φ J * F J + φ J * (∫ τ in Ioi ((J : ℝ) * δ), e τ) := by
    rw [← mul_add, ← htote]
  rw [htotW]
  linarith [hJ, htail, e2, hsum]

end cumulative


section band
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- Rounded-down lower bounds for `k(j)`, `j = 0..12` (from `k(0) > −5.39` and 100 terms of the series). -/
noncomputable def kappa2 : ℕ → ℝ
  | 0 => -5.39 | 1 => -2.043 | 2 => -1.18 | 3 => -0.763 | 4 => -0.473 | 5 => -0.249
  | 6 => -0.066 | 7 => 0.088 | 8 => 0.222 | 9 => 0.339 | 10 => 0.445 | 11 => 0.54
  | 12 => 0.627
  | _ => 0

theorem kappa2_le (j : ℕ) (hj : j ≤ 12) : kappa2 j ≤ archKernel (j : ℝ) := by
  have h0 := archKernel_zero_gt2
  have h1 := archKernel_ge_partial (j : ℝ) 100
  have key : kappa2 j ≤ -5.39 + ∑ n ∈ Finset.range 100, termK n (j : ℝ) := by
    interval_cases j <;>
      (simp only [kappa2, Finset.sum_range_succ, Finset.sum_range_zero, termK]; norm_num)
  linarith

noncomputable def phi2 (j : ℕ) : ℝ :=
  if kappa2 j < 0 then ((((j : ℝ) + 1)) ^ 2 + 1 / 4) ^ 2 * kappa2 j
  else (((j : ℝ)) ^ 2 + 1 / 4) ^ 2 * kappa2 j

theorem cell_lower2 {j : ℕ} (hj : j ≤ 12) {τ : ℝ} (h1 : (j : ℝ) ≤ τ) (h2 : τ ≤ (j : ℝ) + 1) :
    phi2 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have ht : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hk : kappa2 j ≤ archKernel τ := (kappa2_le j hj).trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  unfold phi2
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ ((((j : ℝ) + 1)) ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ ((j : ℝ) + 1) ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc (((j : ℝ) + 1) ^ 2 + 1 / 4) ^ 2 * kappa2 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * kappa2 j := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk (by positivity)
  · have hP : ((j : ℝ) ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : (j : ℝ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : (j : ℝ) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk (not_lt.mp hneg) (by positivity)

theorem tail_lower2 {τ : ℝ} (h : (12 : ℝ) < τ) : phi2 12 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk : kappa2 12 ≤ archKernel τ := by
    have := kappa2_le 12 le_rfl
    refine this.trans (RH.Thesis.Golden.archKernel_mono (by norm_num) ?_)
    norm_num; linarith
  have hκ : (0 : ℝ) ≤ kappa2 12 := by simp only [kappa2]; norm_num
  have hP : (((12 : ℕ) : ℝ)) ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by
    have h12 : ((12 : ℕ) : ℝ) = 12 := by norm_num
    rw [h12]; nlinarith
  have hneg : ¬ kappa2 12 < 0 := not_lt.mpr hκ
  unfold phi2
  rw [if_neg hneg]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hP 2) hk hκ (by positivity)

/-- The band-concentration constants (rounded-up top prolate eigenvalues `λ₀(½ log(17/10) · j)` plus `10⁻³`). -/
noncomputable def theta2 : ℕ → ℝ
  | 1 => 0.169 | 2 => 0.329 | 3 => 0.475 | 4 => 0.602 | 5 => 0.707 | 6 => 0.791
  | 7 => 0.855 | 8 => 0.902 | 9 => 0.935 | 10 => 0.958 | 11 => 0.974 | 12 => 0.984
  | _ => 1

theorem numeric_cert2 :
    0 ≤ phi2 12 + ∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta2 (i + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phi2, kappa2, theta2]
  norm_num [min_def]

/-- **The one analytic input for `(7/5, 17/10]`**: band concentration of level-`17/10` windows
(top prolate eigenvalue of the time-band limiting operator).  NOT PROVED. -/
def BandHyp : Prop :=
  ∀ h : ℝ → ℝ, IsWindow (17 / 10) h → ∀ j : ℕ, 1 ≤ j → j ≤ 12 →
    ∫ τ in Ioc (0 : ℝ) (j : ℝ), cosTransform h τ ^ 2 ≤ theta2 j * (π * ∫ w, h w ^ 2)

lemma IsWindow.mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hxy
    linarith)⟩

/-- Conditional on `BandHyp`, the Fourier-side cumulative bathtub gives the archimedean positivity. -/
theorem arch_nonneg_Q_of_band (hband : BandHyp) {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hx : 1 < x)
    (hx' : x ≤ 17 / 10) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  have hh' : IsWindow (17 / 10) h := IsWindow.mono hx hx' hh
  have hsq := integrable_cosTransform_sq hh
  have hcb := cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1) (T := π * ∫ w, h w ^ 2) (by norm_num) 12 phi2 theta2
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (plancherel_window hh)
    (by
      intro j hj τ hτ
      apply cell_lower2 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail_lower2
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      simpa using hband h hh' j h1 h2)
  have hM0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hT0 : 0 ≤ π * ∫ w, h w ^ 2 := mul_nonneg Real.pi_pos.le hM0
  have hcert := numeric_cert2
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hcb
  have : phi2 12 * (π * ∫ w, h w ^ 2)
      + (∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta2 (i + 1)) * (π * ∫ w, h w ^ 2)
      = (phi2 12 + ∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta2 (i + 1)) * (π * ∫ w, h w ^ 2) := by
    ring
  rw [this]
  exact mul_nonneg hcert hT0

/-- **Conditional photon-free positivity on `(1, 17/10]`**, given the band-concentration input. -/
theorem photonFree_le_1_7_of_band (hband : BandHyp) {x : ℝ} (hx : 1 < x) (hx' : x ≤ 17 / 10)
    {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) : 0 ≤ weilForm x g := by
  obtain ⟨h, hh, hgh⟩ := exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q_of_band hband hh hx hx'
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  have hlt : x < 2 := by linarith
  unfold weilForm
  rw [hM, primeComb_eq_zero_of_lt_two hx hlt, e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end band

end qred

end RH.Thesis.CC

/-! # Hilbert–Schmidt band bounds (new) -/

namespace RH.Thesis.CC.Band
open MeasureTheory Set Real

/-- Taylor polynomial of cosine: `Σ_{m<M} (-1)^m x^{2m}/(2m)!`. -/
noncomputable def cosPoly (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)

@[fun_prop] lemma cosPoly_cont (M : ℕ) : Continuous (cosPoly M) := by
  unfold cosPoly; fun_prop

lemma pow_two_mul_I (M : ℕ) (x : ℝ) :
    ((x : ℂ) * Complex.I) ^ (2 * M) = (((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]
  push_cast
  rw [pow_mul, ← mul_pow]
  ring_nf

lemma cosPoly_eq_re (M : ℕ) (x : ℝ) :
    cosPoly M x = (∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
  induction M with
  | zero => simp [cosPoly]
  | succ M ih =>
    have e : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, Complex.add_re, ← ih]
    have h1 : (((x : ℂ) * Complex.I) ^ (2 * M) / ((2 * M).factorial : ℂ)).re
        = (-1 : ℝ) ^ M * x ^ (2 * M) / ((2 * M).factorial : ℝ) := by
      rw [pow_two_mul_I]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    have h2 : (((x : ℂ) * Complex.I) ^ (2 * M + 1) / ((2 * M + 1).factorial : ℂ)).re = 0 := by
      rw [pow_succ, pow_two_mul_I]
      have : ((((-1 : ℝ) ^ M * x ^ (2 * M) : ℝ) : ℂ) * ((x : ℂ) * Complex.I) / (((2 * M + 1).factorial : ℕ) : ℂ))
          = ((((-1 : ℝ) ^ M * x ^ (2 * M) * x / ((2 * M + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [h2, h1]
    simp only [cosPoly, Finset.sum_range_succ]
    ring

/-- Taylor remainder for cosine (factor 2 from `Complex.exp_bound'`). -/
lemma cosPoly_bound (M : ℕ) (x : ℝ) (hx : |x| ≤ M) :
    |Real.cos x - cosPoly M x| ≤ 2 * (|x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 2 * M) (by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith)
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
  have h1 : Real.cos x - cosPoly M x
      = ((Complex.exp ((x : ℂ) * Complex.I)) - ∑ m ∈ Finset.range (2 * M), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re := by
    rw [cosPoly_eq_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re]
  rw [h1]
  refine (Complex.abs_re_le_norm _).trans (hb.trans (le_of_eq ?_))
  ring

/-- Cauchy–Schwarz for continuous functions on a compact interval. -/
lemma cs_Icc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (u v : ℝ) :
    (∫ w in Icc u v, f w * g w) ^ 2 ≤ (∫ w in Icc u v, f w ^ 2) * (∫ w in Icc u v, g w ^ 2) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc u v) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  set A := ∫ w in Icc u v, f w ^ 2
  set B := ∫ w in Icc u v, g w ^ 2
  set C := ∫ w in Icc u v, f w * g w
  have key : ∀ t : ℝ, 0 ≤ B * t * t + (2 * C) * t + A := by
    intro t
    have h0 : 0 ≤ ∫ w in Icc u v, (f w + t * g w) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
    have e : ∫ w in Icc u v, (f w + t * g w) ^ 2
        = A + 2 * t * C + t ^ 2 * B := by
      have : (fun w => (f w + t * g w) ^ 2)
          = fun w => (f w ^ 2 + (2 * t) * (f w * g w)) + t ^ 2 * g w ^ 2 := by
        funext w; ring
      have i1 : IntegrableOn (fun w => f w ^ 2) (Icc u v) := hI (by fun_prop)
      have i2 : IntegrableOn (fun w => f w * g w) (Icc u v) := hI (by fun_prop)
      have i3 : IntegrableOn (fun w => g w ^ 2) (Icc u v) := hI (by fun_prop)
      have j12 : IntegrableOn (fun w => f w ^ 2 + 2 * t * (f w * g w)) (Icc u v) :=
        i1.add (i2.const_mul (2 * t))
      rw [this, integral_add j12 (i3.const_mul (t ^ 2)),
        integral_add i1 (i2.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    nlinarith [e, h0]
  have := discrim_le_zero (a := B) (b := 2 * C) (c := A) (fun t => by nlinarith [key t])
  unfold discrim at this
  nlinarith

/-- `∫_{-a}^{a} w^{2k} = 2 a^{2k+1}/(2k+1)`. -/
noncomputable def gam (a : ℝ) (k : ℕ) : ℝ := 2 * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

lemma int_pow_even {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : ∫ w in Icc (-a) a, w ^ (2 * k) = gam a k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  unfold gam
  have : (-a) ^ (2 * k + 1) = -a ^ (2 * k + 1) := by
    rw [Odd.neg_pow ⟨k, rfl⟩]
  rw [this]
  push_cast
  ring

lemma poly_prod_int {a : ℝ} (ha : 0 ≤ a) (x y : ℕ → ℝ) (M : ℕ) :
    ∫ w in Icc (-a) a, (∑ m ∈ Finset.range M, x m * w ^ (2 * m)) * (∑ m ∈ Finset.range M, y m * w ^ (2 * m))
      = ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, x m * y m' * gam a (m + m') := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have e : (fun w : ℝ => (∑ m ∈ Finset.range M, x m * w ^ (2 * m)) * (∑ m ∈ Finset.range M, y m * w ^ (2 * m)))
      = fun w => ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, (x m * y m') * w ^ (2 * (m + m')) := by
    funext w
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
    rw [show 2 * (m + m') = 2 * m + 2 * m' by ring, pow_add]; ring
  rw [e, integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun m' _ => hI (by fun_prop)))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_finsetSum _ (fun m' _ => hI (by fun_prop))]
  refine Finset.sum_congr rfl (fun m' _ => ?_)
  rw [integral_const_mul, int_pow_even ha]

section hs
variable {M : ℕ} {c : ℕ → ℕ → ℝ}

/-- `D_n(w) = Σ_m c_{mn} w^{2m}`. -/
noncomputable def Dn (M : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, c m n * w ^ (2 * m)

lemma Dn_cont (n : ℕ) : Continuous (Dn M c n) := by
  unfold Dn; fun_prop

/-- Moments over the support interval. -/
noncomputable def mom (h : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ := ∫ v in Icc (-a) a, h v * v ^ (2 * n)

/-- The quadratic form `Σ c_{mn} μ_m μ_n`. -/
noncomputable def qform (h : ℝ → ℝ) (a : ℝ) (M : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, mom h a n * ∑ m ∈ Finset.range M, c m n * mom h a m

/-- The Hilbert–Schmidt number `∫∫ P²`. -/
noncomputable def Lam (a : ℝ) (M : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M, gam a (n + n') *
    ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, c m n * c m' n' * gam a (m + m')

lemma qform_sq_le {h : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) :
    qform h a M c ^ 2 ≤ (∫ w in Icc (-a) a, h w ^ 2) ^ 2 * Lam a M c := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  set ν := ∫ w in Icc (-a) a, h w ^ 2 with hν
  have hν0 : 0 ≤ ν := setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
  set q : ℝ → ℝ := fun w => ∑ n ∈ Finset.range M, Dn M c n w * mom h a n with hq
  have hqc : Continuous q := by
    simp only [hq]; exact continuous_finsetSum _ (fun n _ => (Dn_cont n).mul continuous_const)
  -- (1) qform = ∫_I h q
  have h1 : qform h a M c = ∫ w in Icc (-a) a, h w * q w := by
    have e : (fun w => h w * q w) = fun w => ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M,
        (mom h a n * c m n) * (h w * w ^ (2 * m)) := by
      funext w
      simp only [hq, Dn, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
      ring
    rw [e, integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _))]
    unfold qform
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [integral_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_const_mul]; unfold mom; ring
  -- (2) Cauchy–Schwarz
  have h2 : qform h a M c ^ 2 ≤ ν * ∫ w in Icc (-a) a, q w ^ 2 := by
    rw [h1]; exact cs_Icc hc hqc _ _
  -- (3) pointwise
  have h3 : ∀ w, q w ^ 2 ≤ ν * ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M,
      Dn M c n w * Dn M c n' w * gam a (n + n') := by
    intro w
    have hqw : q w = ∫ v in Icc (-a) a, h v * (∑ n ∈ Finset.range M, Dn M c n w * v ^ (2 * n)) := by
      rw [show (fun v => h v * (∑ n ∈ Finset.range M, Dn M c n w * v ^ (2 * n)))
          = fun v => ∑ n ∈ Finset.range M, Dn M c n w * (h v * v ^ (2 * n)) by
        funext v; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring)]
      rw [integral_finsetSum _ (fun n _ => (hI (by fun_prop)).const_mul _)]
      simp only [hq, mom, integral_const_mul]
    have hcs := cs_Icc (f := h) (g := fun v => ∑ n ∈ Finset.range M, Dn M c n w * v ^ (2 * n)) hc
      (by fun_prop) (-a) a
    rw [← hqw] at hcs
    refine hcs.trans (le_of_eq ?_)
    congr 1
    simp only [sq]
    exact poly_prod_int ha (fun n => Dn M c n w) (fun n => Dn M c n w) M
  -- (4)
  have h4 : ∫ w in Icc (-a) a, q w ^ 2 ≤ ν * Lam a M c := by
    have hR : ∫ w in Icc (-a) a, ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M,
        Dn M c n w * Dn M c n' w * gam a (n + n') = Lam a M c := by
      have hcont : ∀ n n', Continuous (fun w => Dn M c n w * Dn M c n' w * gam a (n + n')) :=
        fun n n' => ((Dn_cont n).mul (Dn_cont n')).mul continuous_const
      rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun n' _ => hI (hcont n n')))]
      unfold Lam
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [integral_finsetSum _ (fun n' _ => hI (hcont n n'))]
      refine Finset.sum_congr rfl (fun n' _ => ?_)
      rw [integral_mul_const, mul_comm]
      congr 1
      exact poly_prod_int ha (fun m => c m n) (fun m => c m n') M
    calc ∫ w in Icc (-a) a, q w ^ 2
        ≤ ∫ w in Icc (-a) a, ν * ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M,
            Dn M c n w * Dn M c n' w * gam a (n + n') := by
          refine setIntegral_mono_on (hI (by fun_prop)) ?_ measurableSet_Icc (fun w _ => h3 w)
          refine (hI ?_).const_mul ν
          exact continuous_finsetSum _ (fun n _ => continuous_finsetSum _ (fun n' _ =>
            ((Dn_cont n).mul (Dn_cont n')).mul continuous_const))
      _ = ν * Lam a M c := by rw [integral_const_mul, hR]
  nlinarith [h2, h4, hν0]


/-- Cosine coefficient `(-1)^m/(2m)!`. -/
noncomputable def bco (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((2 * m).factorial : ℝ)

/-- The kernel coefficients `c_{mn}(T) = b_m b_n T^{2m+2n+1}/(2m+2n+1)`. -/
noncomputable def cT (T : ℝ) (m n : ℕ) : ℝ := bco m * bco n * (T ^ (2 * m + 2 * n + 1) / ((2 * m + 2 * n + 1 : ℕ) : ℝ))

lemma int_pow_Ioc {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ∫ τ in Ioc 0 T, τ ^ k = T ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [← intervalIntegral.integral_of_le hT, integral_pow]
  simp

/-- The Taylor polynomial `p(τ) = Σ b_m τ^{2m} μ_m`. -/
noncomputable def ppoly (h : ℝ → ℝ) (a : ℝ) (M : ℕ) (τ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, bco m * τ ^ (2 * m) * mom h a m

lemma ppoly_sq_int {h : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Ioc 0 T, ppoly h a M τ ^ 2 = qform h a M (cT T) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 T) := fun hF =>
    (hF.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have e : (fun τ => ppoly h a M τ ^ 2) = fun τ => ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
      (bco m * mom h a m * (bco n * mom h a n)) * τ ^ (2 * m + 2 * n) := by
    funext τ
    unfold ppoly
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [pow_add]; ring
  rw [e, integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => (hI (by fun_prop))))]
  calc ∑ m ∈ Finset.range M, ∫ τ in Ioc 0 T, ∑ n ∈ Finset.range M,
        (bco m * mom h a m * (bco n * mom h a n)) * τ ^ (2 * m + 2 * n)
      = ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
        (bco m * mom h a m * (bco n * mom h a n)) * (T ^ (2 * m + 2 * n + 1) / ((2 * m + 2 * n + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [integral_finsetSum _ (fun n _ => hI (by fun_prop))]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [integral_const_mul, int_pow_Ioc hT]
    _ = qform h a M (cT T) := by
        unfold qform cT
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        ring


section remainder
variable {h : ℝ → ℝ} {a : ℝ}
open RH.Thesis

lemma full_eq_Icc (hs : ∀ w, a < |w| → h w = 0) (F : ℝ → ℝ) :
    ∫ w, h w * F w = ∫ w in Icc (-a) a, h w * F w := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  have : a < |w| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hw
    rcases hw with h1 | h1
    · linarith [neg_abs_le w]
    · linarith [le_abs_self w]
  rw [hs w this, zero_mul]

lemma cosT_eq (hs : ∀ w, a < |w| → h w = 0) (τ : ℝ) :
    cosTransform h τ = ∫ w in Icc (-a) a, h w * Real.cos (τ * w) := full_eq_Icc hs _

lemma ppoly_eq (hc : Continuous h) (τ : ℝ) :
    ppoly h a M τ = ∫ w in Icc (-a) a, h w * cosPoly M (τ * w) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have e : (fun w => h w * cosPoly M (τ * w)) = fun w => ∑ m ∈ Finset.range M,
      (bco m * τ ^ (2 * m)) * (h w * w ^ (2 * m)) := by
    funext w
    unfold cosPoly bco
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [mul_pow]; ring
  rw [e, integral_finsetSum _ (fun m _ => (hI (by fun_prop)).const_mul _)]
  unfold ppoly mom
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [integral_const_mul]

lemma abs_cosT_le (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w in Icc (-a) a, |h w| := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rw [cosT_eq hs]
  refine (abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_on (hI (by fun_prop)) (hI (by fun_prop)) measurableSet_Icc (fun w _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma rho_bound (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0) (ha : 0 ≤ a) {T τ : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (haT : a * T ≤ M) :
    |cosTransform h τ - ppoly h a M τ|
      ≤ (∫ w in Icc (-a) a, |h w|) * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ))) := by
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Icc (-a) a) := fun hF =>
    hF.continuousOn.integrableOn_compact isCompact_Icc
  rw [cosT_eq hs, ppoly_eq hc, ← integral_sub (hI (by fun_prop)) (hI (by fun_prop))]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_mul_const]
  refine setIntegral_mono_on (hI (by fun_prop)) ((hI (by fun_prop)).mul_const _) measurableSet_Icc (fun w hw => ?_)
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hw' : |τ * w| ≤ a * T := by
    rw [abs_mul, abs_of_nonneg hτ]
    have : |w| ≤ a := abs_le.mpr ⟨hw.1, hw.2⟩
    have := mul_le_mul hτT this (abs_nonneg w) (hτ.trans hτT)
    linarith
  have hb := cosPoly_bound M (τ * w) (hw'.trans haT)
  refine hb.trans ?_
  have hp : |τ * w| ^ (2 * M) ≤ (a * T) ^ (2 * M) := pow_le_pow_left₀ (abs_nonneg _) hw' _
  have hf : (0 : ℝ) < ((2 * M).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_le_mul_iff_of_pos_left (by norm_num)]
  exact div_le_div_of_nonneg_right hp hf.le


/-- `(∫_I |h|)² ≤ 2a · ∫ h²`. -/
lemma sq_L1_le (hc : Continuous h) (ha : 0 ≤ a) :
    (∫ w in Icc (-a) a, |h w|) ^ 2 ≤ (2 * a) * ∫ w in Icc (-a) a, h w ^ 2 := by
  have := cs_Icc (f := fun w => |h w|) (g := fun _ => (1 : ℝ)) hc.abs continuous_const (-a) a
  simp only [mul_one, sq_abs, one_pow] at this
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
  simp only [smul_eq_mul, mul_one] at this
  nlinarith [this]

theorem band_core {T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hc : Continuous h) (hs : ∀ w, a < |w| → h w = 0)
    (haT : a * T ≤ M) (hr : 2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)) ≤ 1)
    (hint : IntegrableOn (fun τ => cosTransform h τ ^ 2) (Ioc 0 T)) {s : ℝ} (hs0 : 0 ≤ s)
    (hLam : Lam a M (cT T) ≤ s ^ 2) :
    ∫ τ in Ioc 0 T, cosTransform h τ ^ 2
      ≤ (∫ w, h w ^ 2) * (s + 6 * a * T * (2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)))) := by
  set r := 2 * ((a * T) ^ (2 * M) / ((2 * M).factorial : ℝ)) with hr_def
  have hr0 : 0 ≤ r := by positivity
  set ν := ∫ w in Icc (-a) a, h w ^ 2 with hν
  have hν0 : 0 ≤ ν := setIntegral_nonneg measurableSet_Icc (fun w _ => sq_nonneg _)
  have hfull : ∫ w, h w ^ 2 = ν := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have : a < |w| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hw
      rcases hw with h1 | h1
      · linarith [neg_abs_le w]
      · linarith [le_abs_self w]
    rw [hs w this]; ring
  rw [hfull]
  set L := ∫ w in Icc (-a) a, |h w| with hL
  have hL0 : 0 ≤ L := setIntegral_nonneg measurableSet_Icc (fun w _ => abs_nonneg _)
  have hL2 : L ^ 2 ≤ (2 * a) * ν := sq_L1_le hc ha
  -- the polynomial part
  have hA : ∫ τ in Ioc 0 T, ppoly h a M τ ^ 2 ≤ ν * s := by
    rw [ppoly_sq_int hT]
    have h1 := qform_sq_le (M := M) (c := cT T) ha hc hs
    have h2 : qform h a M (cT T) ^ 2 ≤ (ν * s) ^ 2 := by
      refine h1.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hLam (sq_nonneg ν)
    have := abs_le_of_sq_le_sq h2 (mul_nonneg hν0 hs0)
    exact (le_abs_self _).trans this
  -- pointwise comparison
  have hI : ∀ {F : ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 T) := fun hF =>
    (hF.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hpp : IntegrableOn (fun τ => ppoly h a M τ ^ 2) (Ioc 0 T) := by
    refine hI ?_
    unfold ppoly; fun_prop
  have hpt : ∀ τ ∈ Ioc 0 T, cosTransform h τ ^ 2 ≤ ppoly h a M τ ^ 2 + 3 * r * L ^ 2 := by
    intro τ hτ
    have hρ := rho_bound (M := M) hc hs ha hτ.1.le hτ.2 haT
    have hĥ := abs_cosT_le hc hs τ
    set ρ := cosTransform h τ - ppoly h a M τ with hρ_def
    have hρ' : |ρ| ≤ L * r := hρ
    have hp : ppoly h a M τ = cosTransform h τ - ρ := by rw [hρ_def]; ring
    have hLr : L * r ≤ L := by nlinarith
    have : cosTransform h τ ^ 2 - ppoly h a M τ ^ 2 = ρ * (2 * cosTransform h τ - ρ) := by
      rw [hp]; ring
    have h3 : ρ * (2 * cosTransform h τ - ρ) ≤ |ρ| * (2 * |cosTransform h τ| + |ρ|) := by
      calc ρ * (2 * cosTransform h τ - ρ) ≤ |ρ * (2 * cosTransform h τ - ρ)| := le_abs_self _
        _ = |ρ| * |2 * cosTransform h τ - ρ| := abs_mul _ _
        _ ≤ |ρ| * (2 * |cosTransform h τ| + |ρ|) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |2 * cosTransform h τ - ρ| ≤ |2 * cosTransform h τ| + |ρ| := abs_sub _ _
            _ = 2 * |cosTransform h τ| + |ρ| := by rw [abs_mul]; norm_num
    have h4 : |ρ| * (2 * |cosTransform h τ| + |ρ|) ≤ (L * r) * (2 * L + L) := by
      apply mul_le_mul hρ' (by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg hL0 hr0, mul_nonneg (mul_nonneg hL0 hr0) hL0]
  have hconst : IntegrableOn (fun _ : ℝ => 3 * r * L ^ 2) (Ioc 0 T) := hI continuous_const
  have hsum : IntegrableOn (fun τ => ppoly h a M τ ^ 2 + 3 * r * L ^ 2) (Ioc 0 T) := hpp.add hconst
  have hmono := setIntegral_mono_on hint hsum measurableSet_Ioc (fun τ hτ => hpt τ hτ)
  rw [integral_add hpp hconst, setIntegral_const] at hmono
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hmono
  simp only [smul_eq_mul, sub_zero] at hmono
  have h5 : T * (3 * r * L ^ 2) ≤ T * (3 * r * ((2 * a) * ν)) := by
    apply mul_le_mul_of_nonneg_left _ hT
    exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  nlinarith [hmono, hA, h5]

end remainder

end hs


section rational

/-- Rational versions of the coefficients, for certification by kernel computation. -/
def bq (m : ℕ) : ℚ := (-1 : ℚ) ^ m / ((2 * m).factorial : ℚ)
def cq (T : ℚ) (m n : ℕ) : ℚ := bq m * bq n * (T ^ (2 * m + 2 * n + 1) / ((2 * m + 2 * n + 1 : ℕ) : ℚ))
def gq (a : ℚ) (k : ℕ) : ℚ := 2 * a ^ (2 * k + 1) / (2 * (k : ℚ) + 1)
def LamQ (a : ℚ) (M : ℕ) (T : ℚ) : ℚ :=
  ∑ n ∈ Finset.range M, ∑ n' ∈ Finset.range M, gq a (n + n') *
    ∑ m ∈ Finset.range M, ∑ m' ∈ Finset.range M, cq T m n * cq T m' n' * gq a (m + m')

lemma cast_LamQ (a T : ℚ) (M : ℕ) : ((LamQ a M T : ℚ) : ℝ) = Lam (a : ℝ) M (cT (T : ℝ)) := by
  unfold LamQ Lam cq bq gq cT bco gam
  push_cast
  rfl

example : LamQ (2351/10000) 7 12 ≤ 10 := by decide +kernel

end rational


section final8
open RH.Thesis

lemma log_eight_fifths_le : Real.log (8 / 5 : ℝ) ≤ 0.4702 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (0.4702 : ℝ)) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- One band constant: for a window at level `x` with `log x ≤ 0.4702` and `T ∈ ℕ`. -/
theorem band_gen {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.4702) (hh : IsWindow x h)
    (T : ℕ) (s θ : ℚ) (hs0 : 0 ≤ s) (hT7 : (2351 / 10000 : ℝ) * T ≤ 7)
    (hrr : 2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ)) ≤ 1)
    (hL : LamQ (2351 / 10000) 7 T ≤ s ^ 2)
    (hθ : (s : ℝ) + 6 * (2351 / 10000) * T * (2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ)))
      ≤ θ * 3.1415) :
    ∫ τ in Ioc 0 (T : ℝ), cosTransform h τ ^ 2 ≤ (θ : ℝ) * (π * ∫ w, h w ^ 2) := by
  have hsupp : ∀ w, (2351 / 10000 : ℝ) < |w| → h w = 0 := fun w hw =>
    hh.support w (by linarith)
  have hLr : Lam (2351 / 10000) 7 (cT (T : ℝ)) ≤ (s : ℝ) ^ 2 := by
    have := cast_LamQ (2351 / 10000) (T : ℚ) 7
    push_cast at this
    rw [← this]
    exact_mod_cast hL
  have hcore := band_core (M := 7) (a := 2351 / 10000) (T := (T : ℝ)) (by norm_num) (by positivity)
    hh.smooth.continuous hsupp (by simpa [mul_comm] using hT7) (by simpa using hrr)
    (integrable_cosTransform_sq hh).integrableOn (s := (s : ℝ)) (by exact_mod_cast hs0) hLr
  refine hcore.trans ?_
  have hν : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hθ0 : (0 : ℝ) ≤ θ := by
    have : (0 : ℝ) ≤ (s : ℝ) + 6 * (2351 / 10000) * T * (2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ))) := by
      have : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
      positivity
    nlinarith
  calc (∫ w, h w ^ 2) * ((s : ℝ) + 6 * (2351 / 10000) * T * (2 * (((2351 / 10000 : ℝ) * T) ^ 14 / ((14).factorial : ℝ))))
      ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * 3.1415) := mul_le_mul_of_nonneg_left hθ hν
    _ ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * π) := by
        apply mul_le_mul_of_nonneg_left _ hν
        exact mul_le_mul_of_nonneg_left hπ hθ0
    _ = (θ : ℝ) * (π * ∫ w, h w ^ 2) := by ring


/-- Rounded-up band constants for level `8/5` (rational). -/
def thetaq : ℕ → ℚ
  | 1 => 149 / 1000
  | 2 => 293 / 1000
  | 3 => 426 / 1000
  | 4 => 545 / 1000
  | 5 => 649 / 1000
  | 6 => 735 / 1000
  | 7 => 805 / 1000
  | 8 => 859 / 1000
  | 9 => 901 / 1000
  | 10 => 934 / 1000
  | 11 => 959 / 1000
  | 12 => 981 / 1000
  | _ => 1

noncomputable def theta8 (j : ℕ) : ℝ := (thetaq j : ℝ)

/-- **Band concentration for windows of level `x` with `log x ≤ 0.4702` (so `x ≤ 8/5`)**, proved through the
Hilbert–Schmidt bound on the truncated Taylor kernel: `∫_{(0,j]} ĥ² ≤ theta8 j · π ∫h²`, `j = 1..12`. -/
theorem band8 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.4702) (hh : IsWindow x h) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : j ≤ 12) :
    ∫ τ in Ioc 0 (j : ℝ), cosTransform h τ ^ 2 ≤ theta8 j * (π * ∫ w, h w ^ 2) := by
  interval_cases j
  · exact band_gen hlog hh 1 (468 / 1000) (thetaq 1) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 2 (918 / 1000) (thetaq 2) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 3 (1337 / 1000) (thetaq 3) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 4 (1712 / 1000) (thetaq 4) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 5 (2036 / 1000) (thetaq 5) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 6 (2307 / 1000) (thetaq 6) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 7 (2526 / 1000) (thetaq 7) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 8 (2698 / 1000) (thetaq 8) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 9 (2830 / 1000) (thetaq 9) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 10 (2931 / 1000) (thetaq 10) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 11 (3012 / 1000) (thetaq 11) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])
  · exact band_gen hlog hh 12 (3081 / 1000) (thetaq 12) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq, Nat.factorial])


theorem numeric_cert8 :
    0 ≤ phi2 12 + ∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta8 (i + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phi2, kappa2, theta8, thetaq]
  norm_num [min_def]

/-- The archimedean positivity at levels `1 < x`, `log x ≤ 0.4702`, from the proved band bound. -/
theorem arch_nonneg_Q_8 {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hlog : Real.log x ≤ 0.4702) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  have hsq := integrable_cosTransform_sq hh
  have hcb := cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1) (T := π * ∫ w, h w ^ 2) (by norm_num) 12 phi2 theta8
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (plancherel_window hh)
    (by
      intro j hj τ hτ
      apply cell_lower2 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail_lower2
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      simpa using band8 hlog hh j h1 h2)
  have hM0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hT0 : 0 ≤ π * ∫ w, h w ^ 2 := mul_nonneg Real.pi_pos.le hM0
  have hcert := numeric_cert8
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hcb
  have : phi2 12 * (π * ∫ w, h w ^ 2)
      + (∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta8 (i + 1)) * (π * ∫ w, h w ^ 2)
      = (phi2 12 + ∑ i ∈ Finset.range 12, min 0 (phi2 i - phi2 (i + 1)) * theta8 (i + 1)) * (π * ∫ w, h w ^ 2) := by
    ring
  rw [this]
  exact mul_nonneg hcert hT0

theorem photonFree_le_eight_fifths : ∀ x : ℝ, 1 < x → x ≤ 8 / 5 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro x hx hx' g hg hM
  have hlog : Real.log x ≤ 0.4702 :=
    (Real.log_le_log (by linarith) hx').trans log_eight_fifths_le
  obtain ⟨h, hh, hgh⟩ := exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q_8 hh hlog
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  have hlt : x < 2 := by linarith
  unfold weilForm
  rw [hM, primeComb_eq_zero_of_lt_two hx hlt, e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end final8


/-! ## Level `17/10`: nodes at `j/2`, `j ≤ 24` -/

section level17
open RH.Thesis

lemma log_seventeen_tenths_le : Real.log (17 / 10 : ℝ) ≤ 0.5308 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (0.5308 : ℝ)) (by norm_num) 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- Trivial band bound `θ = 1` (Plancherel). -/
theorem band_one {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Ioc 0 T, cosTransform h τ ^ 2 ≤ 1 * (π * ∫ w, h w ^ 2) := by
  rw [← plancherel_window hh, one_mul]
  exact setIntegral_mono_set (integrable_cosTransform_sq hh).integrableOn
    (Filter.Eventually.of_forall (fun τ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun τ (hτ : τ ∈ Ioc 0 T) => hτ.1))

/-- One band constant at a node `T = j/2` for level `17/10`. -/
theorem band_node {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h)
    (j : ℕ) (s θ : ℚ) (hs0 : 0 ≤ s) (hT7 : (2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2)) ≤ 7)
    (hrr : 2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ)) ≤ 1)
    (hL : LamQ (2654 / 10000) 7 ((j : ℚ) / 2) ≤ s ^ 2)
    (hθ : (s : ℝ) + 6 * (2654 / 10000) * ((j : ℝ) * (1 / 2)) *
        (2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ))) ≤ θ * 3.1415) :
    ∫ τ in Ioc 0 ((j : ℝ) * (1 / 2)), cosTransform h τ ^ 2 ≤ (θ : ℝ) * (π * ∫ w, h w ^ 2) := by
  have hsupp : ∀ w, (2654 / 10000 : ℝ) < |w| → h w = 0 := fun w hw =>
    hh.support w (by linarith)
  have hLr : Lam (2654 / 10000) 7 (cT ((j : ℝ) * (1 / 2))) ≤ (s : ℝ) ^ 2 := by
    have := cast_LamQ (2654 / 10000) ((j : ℚ) / 2) 7
    push_cast at this
    have e : (j : ℝ) / 2 = (j : ℝ) * (1 / 2) := by ring
    rw [e] at this
    rw [← this]
    exact_mod_cast hL
  have hT0 : (0 : ℝ) ≤ (j : ℝ) * (1 / 2) := by positivity
  have hcore := band_core (M := 7) (a := 2654 / 10000) (T := (j : ℝ) * (1 / 2)) (by norm_num) hT0
    hh.smooth.continuous hsupp hT7 hrr
    (integrable_cosTransform_sq hh).integrableOn (s := (s : ℝ)) (by exact_mod_cast hs0) hLr
  refine hcore.trans ?_
  have hν : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hθ0 : (0 : ℝ) ≤ θ := by
    have : (0 : ℝ) ≤ (s : ℝ) + 6 * (2654 / 10000) * ((j : ℝ) * (1 / 2)) *
        (2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ))) := by
      have : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
      positivity
    nlinarith
  calc (∫ w, h w ^ 2) * ((s : ℝ) + 6 * (2654 / 10000) * ((j : ℝ) * (1 / 2)) *
        (2 * (((2654 / 10000 : ℝ) * ((j : ℝ) * (1 / 2))) ^ 14 / ((14).factorial : ℝ))))
      ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * 3.1415) := mul_le_mul_of_nonneg_left hθ hν
    _ ≤ (∫ w, h w ^ 2) * ((θ : ℝ) * π) := by
        apply mul_le_mul_of_nonneg_left _ hν
        exact mul_le_mul_of_nonneg_left hπ hθ0
    _ = (θ : ℝ) * (π * ∫ w, h w ^ 2) := by ring

def kappaq : ℕ → ℚ
  | 0 => (-5390 : ℚ) / 1000
  | 1 => (-3350 : ℚ) / 1000
  | 2 => (-2043 : ℚ) / 1000
  | 3 => (-1499 : ℚ) / 1000
  | 4 => (-1180 : ℚ) / 1000
  | 5 => (-948 : ℚ) / 1000
  | 6 => (-763 : ℚ) / 1000
  | 7 => (-607 : ℚ) / 1000
  | 8 => (-473 : ℚ) / 1000
  | 9 => (-354 : ℚ) / 1000
  | 10 => (-249 : ℚ) / 1000
  | 11 => (-153 : ℚ) / 1000
  | 12 => (-66 : ℚ) / 1000
  | 13 => (14 : ℚ) / 1000
  | 14 => (88 : ℚ) / 1000
  | 15 => (157 : ℚ) / 1000
  | 16 => (222 : ℚ) / 1000
  | 17 => (282 : ℚ) / 1000
  | 18 => (339 : ℚ) / 1000
  | 19 => (394 : ℚ) / 1000
  | 20 => (445 : ℚ) / 1000
  | 21 => (493 : ℚ) / 1000
  | 22 => (540 : ℚ) / 1000
  | 23 => (584 : ℚ) / 1000
  | 24 => (627 : ℚ) / 1000
  | _ => 0

def thetaq17 : ℕ → ℚ
  | 1 => 85 / 1000
  | 2 => 168 / 1000
  | 3 => 250 / 1000
  | 4 => 328 / 1000
  | 5 => 403 / 1000
  | 6 => 474 / 1000
  | 7 => 540 / 1000
  | 8 => 601 / 1000
  | 9 => 656 / 1000
  | 10 => 706 / 1000
  | 11 => 751 / 1000
  | 12 => 790 / 1000
  | 13 => 825 / 1000
  | 14 => 855 / 1000
  | 15 => 880 / 1000
  | 16 => 902 / 1000
  | 17 => 921 / 1000
  | 18 => 938 / 1000
  | 19 => 953 / 1000
  | 20 => 966 / 1000
  | 21 => 978 / 1000
  | 22 => 991 / 1000
  | 23 => 1000 / 1000
  | 24 => 1000 / 1000
  | _ => 1

noncomputable def theta17 (j : ℕ) : ℝ := (thetaq17 j : ℝ)

theorem band17_1 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((1 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 1 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 1 (265 / 1000) (thetaq17 1) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_2 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((2 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 2 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 2 (527 / 1000) (thetaq17 2) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_3 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((3 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 3 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 3 (783 / 1000) (thetaq17 3) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_4 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((4 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 4 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 4 (1030 / 1000) (thetaq17 4) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_5 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((5 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 5 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 5 (1265 / 1000) (thetaq17 5) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_6 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((6 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 6 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 6 (1488 / 1000) (thetaq17 6) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_7 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((7 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 7 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 7 (1695 / 1000) (thetaq17 7) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_8 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((8 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 8 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 8 (1886 / 1000) (thetaq17 8) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_9 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((9 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 9 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 9 (2060 / 1000) (thetaq17 9) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_10 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((10 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 10 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 10 (2217 / 1000) (thetaq17 10) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_11 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((11 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 11 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 11 (2357 / 1000) (thetaq17 11) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_12 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((12 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 12 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 12 (2481 / 1000) (thetaq17 12) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_13 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((13 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 13 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 13 (2589 / 1000) (thetaq17 13) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_14 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((14 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 14 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 14 (2683 / 1000) (thetaq17 14) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_15 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((15 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 15 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 15 (2764 / 1000) (thetaq17 15) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_16 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((16 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 16 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 16 (2833 / 1000) (thetaq17 16) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_17 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((17 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 17 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 17 (2893 / 1000) (thetaq17 17) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_18 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((18 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 18 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 18 (2945 / 1000) (thetaq17 18) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_19 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((19 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 19 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 19 (2991 / 1000) (thetaq17 19) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_20 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((20 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 20 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 20 (3032 / 1000) (thetaq17 20) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_21 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((21 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 21 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 21 (3071 / 1000) (thetaq17 21) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17_22 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) :
    ∫ τ in Ioc 0 ((22 : ℕ) * (1 / 2 : ℝ)), cosTransform h τ ^ 2 ≤ theta17 22 * (π * ∫ w, h w ^ 2) :=
  band_node hlog hh 22 (3110 / 1000) (thetaq17 22) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by decide +kernel) (by norm_num [thetaq17, Nat.factorial])

theorem band17 {x : ℝ} {h : ℝ → ℝ} (hlog : Real.log x ≤ 0.5308) (hh : IsWindow x h) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : j ≤ 24) :
    ∫ τ in Ioc 0 ((j : ℝ) * (1 / 2)), cosTransform h τ ^ 2 ≤ theta17 j * (π * ∫ w, h w ^ 2) := by
  interval_cases j
  · exact band17_1 hlog hh
  · exact band17_2 hlog hh
  · exact band17_3 hlog hh
  · exact band17_4 hlog hh
  · exact band17_5 hlog hh
  · exact band17_6 hlog hh
  · exact band17_7 hlog hh
  · exact band17_8 hlog hh
  · exact band17_9 hlog hh
  · exact band17_10 hlog hh
  · exact band17_11 hlog hh
  · exact band17_12 hlog hh
  · exact band17_13 hlog hh
  · exact band17_14 hlog hh
  · exact band17_15 hlog hh
  · exact band17_16 hlog hh
  · exact band17_17 hlog hh
  · exact band17_18 hlog hh
  · exact band17_19 hlog hh
  · exact band17_20 hlog hh
  · exact band17_21 hlog hh
  · exact band17_22 hlog hh
  · have := band_one hh (T := (23 : ℝ) * (1 / 2)) (by norm_num)
    simpa [theta17, thetaq17] using this
  · have := band_one hh (T := (24 : ℝ) * (1 / 2)) (by norm_num)
    simpa [theta17, thetaq17] using this


/-! ### Lower bounds for `k(j/2)`, `j ≤ 24`, by kernel computation over `ℚ` -/

def termKq (n : ℕ) (τ : ℚ) : ℚ :=
  1 / ((n : ℚ) + 1 / 4) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)

def sumKq (N : ℕ) (τ : ℚ) : ℚ := ∑ n ∈ Finset.range N, termKq n τ

lemma cast_sumKq (N : ℕ) (τ : ℚ) : ((sumKq N τ : ℚ) : ℝ) = ∑ n ∈ Finset.range N, termK n (τ : ℝ) := by
  unfold sumKq termKq termK
  push_cast
  rfl

theorem kappaq_le (j : ℕ) (hj : j ≤ 24) : (kappaq j : ℝ) ≤ archKernel ((j : ℝ) / 2) := by
  have h0 := archKernel_zero_gt2
  have h1 := archKernel_ge_partial ((j : ℝ) / 2) 100
  have key : kappaq j ≤ -539 / 100 + sumKq 100 ((j : ℚ) / 2) := by
    interval_cases j <;> decide +kernel
  have key2 : ((kappaq j : ℚ) : ℝ) ≤ ((-539 / 100 + sumKq 100 ((j : ℚ) / 2) : ℚ) : ℝ) := by
    exact_mod_cast key
  have e := cast_sumKq 100 ((j : ℚ) / 2)
  push_cast at key2 e
  rw [e] at key2
  norm_num at key2 h0
  linarith

lemma cell_gen {κ t u τ : ℝ} (ht : 0 ≤ t) (hk : κ ≤ archKernel t) (h1 : t ≤ τ) (h2 : τ ≤ u) :
    (if κ < 0 then (u ^ 2 + 1 / 4) ^ 2 * κ else (t ^ 2 + 1 / 4) ^ 2 * κ)
      ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hk' : κ ≤ archKernel τ := hk.trans (RH.Thesis.Golden.archKernel_mono ht h1)
  have hτ0 : 0 ≤ τ := le_trans ht h1
  split_ifs with hneg
  · have hP : (τ ^ 2 + 1 / 4) ^ 2 ≤ (u ^ 2 + 1 / 4) ^ 2 := by
      have : τ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hτ0 h2 2
      have h3 : τ ^ 2 + 1 / 4 ≤ u ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    calc (u ^ 2 + 1 / 4) ^ 2 * κ ≤ (τ ^ 2 + 1 / 4) ^ 2 * κ := by nlinarith
      _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := mul_le_mul_of_nonneg_left hk' (by positivity)
  · have hP : (t ^ 2 + 1 / 4) ^ 2 ≤ (τ ^ 2 + 1 / 4) ^ 2 := by
      have : t ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ ht h1 2
      have h3 : t ^ 2 + 1 / 4 ≤ τ ^ 2 + 1 / 4 := by linarith
      exact pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hP hk' (not_lt.mp hneg) (by positivity)

noncomputable def phi17 (j : ℕ) : ℝ :=
  if (kappaq j : ℝ) < 0 then ((((j : ℝ) + 1) / 2) ^ 2 + 1 / 4) ^ 2 * kappaq j
  else (((j : ℝ) / 2) ^ 2 + 1 / 4) ^ 2 * kappaq j

theorem cell17 {j : ℕ} (hj : j ≤ 24) {τ : ℝ} (h1 : (j : ℝ) / 2 ≤ τ) (h2 : τ ≤ ((j : ℝ) + 1) / 2) :
    phi17 j ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ :=
  cell_gen (by positivity) (kappaq_le j hj) h1 h2

theorem tail17 {τ : ℝ} (h : (12 : ℝ) < τ) : phi17 24 ≤ (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ := by
  have hneg : ¬ ((kappaq 24 : ℚ) : ℝ) < 0 := by norm_num [kappaq]
  have := cell_gen (κ := (kappaq 24 : ℝ)) (t := ((24 : ℕ) : ℝ) / 2) (u := τ) (τ := τ) (by positivity)
    (kappaq_le 24 le_rfl) (by norm_num; linarith) le_rfl
  rw [if_neg hneg] at this
  unfold phi17
  rw [if_neg hneg]
  exact this

theorem numeric_cert17 :
    0 ≤ phi17 24 + ∑ i ∈ Finset.range 24, min 0 (phi17 i - phi17 (i + 1)) * theta17 (i + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phi17, kappaq, theta17, thetaq17]
  norm_num [min_def]


/-- Archimedean positivity at levels `log x ≤ 0.5308` (`x ≤ 17/10`) from the proved band bounds. -/
theorem arch_nonneg_Q_17 {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (hlog : Real.log x ≤ 0.5308) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
  by_cases hI : IntegrableOn (fun τ => ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ) (Ioi 0)
  swap
  · rw [integral_undef hI]
  have hsq := integrable_cosTransform_sq hh
  have hcb := cumulative_bathtub (W := fun τ => (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ)
    (e := fun τ => cosTransform h τ ^ 2) (δ := 1 / 2) (T := π * ∫ w, h w ^ 2) (by norm_num) 24 phi17 theta17
    (fun τ => sq_nonneg _) hsq.integrableOn
    (by
      refine hI.congr_fun (fun τ _ => ?_) measurableSet_Ioi
      simp only; ring)
    (plancherel_window hh)
    (by
      intro j hj τ hτ
      apply cell17 (by omega)
      · have := hτ.1; linarith
      · have := hτ.2; linarith)
    (by
      intro τ hτ
      apply tail17
      push_cast at hτ; linarith)
    (by
      intro j h1 h2
      exact band17 hlog hh j h1 h2)
  have hM0 : 0 ≤ ∫ w, h w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hT0 : 0 ≤ π * ∫ w, h w ^ 2 := mul_nonneg Real.pi_pos.le hM0
  have hcert := numeric_cert17
  have e1 : ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), (τ ^ 2 + 1 / 4) ^ 2 * archKernel τ * cosTransform h τ ^ 2 := by
    congr 1; funext τ; ring
  rw [e1]
  refine le_trans ?_ hcb
  have : phi17 24 * (π * ∫ w, h w ^ 2)
      + (∑ i ∈ Finset.range 24, min 0 (phi17 i - phi17 (i + 1)) * theta17 (i + 1)) * (π * ∫ w, h w ^ 2)
      = (phi17 24 + ∑ i ∈ Finset.range 24, min 0 (phi17 i - phi17 (i + 1)) * theta17 (i + 1)) * (π * ∫ w, h w ^ 2) := by
    ring
  rw [this]
  exact mul_nonneg hcert hT0

/-- **Photon-free positivity at every level `1 < x ≤ 17/10`.** -/
theorem photonFree_le_seventeen_tenths : ∀ x : ℝ, 1 < x → x ≤ 17 / 10 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro x hx hx' g hg hM
  have hlog : Real.log x ≤ 0.5308 :=
    (Real.log_le_log (by linarith) hx').trans log_seventeen_tenths_le
  obtain ⟨h, hh, hgh⟩ := exists_Qpre hx hg hM
  have hgeq : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hcs : HasCompactSupport h := window_hasCompactSupport hh
  have hfour : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ; rw [hgeq]; exact cosTransform_Q hh.smooth hcs τ
  have harch := arch_nonneg_Q_17 hh hlog
  have e : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ
      = ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ := by
    congr 1; funext τ; rw [hfour]
  have hlt : x < 2 := by linarith
  unfold weilForm
  rw [hM, primeComb_eq_zero_of_lt_two hx hlt, e]
  have : 0 ≤ (1 / π) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 2 + 1 / 4) * cosTransform h τ) ^ 2 * archKernel τ :=
    mul_nonneg (by positivity) harch
  linarith

end level17

end RH.Thesis.CC.Band
