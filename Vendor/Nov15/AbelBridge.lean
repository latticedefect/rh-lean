-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean@ed6b75ee (lines 5-149; commit ed6b75ee, the Abel bridge from prime sums to the pole-compensated error): the module laid out at Gate A as Plans.Nov15.AbelBridge, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit62. Do not edit; regenerate.
import Vendor.Nov15.PoleReader
import Definitions.Def_PoleReader

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- `|errP t| ≤ t² + 1` for `t ≥ 0`. -/
lemma abs_errP_le_vendored {t : ℝ} (ht : 0 ≤ t) : |errP t| ≤ t ^ 2 + 1 := by
  rw [errP_eq_vendored]
  have h1 := abs_err0_le_vendored ht
  have h2 := frac_nonneg_vendored ht
  have h3 := frac_le_one_vendored t
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- Sums over `Icc 0 n` of a function vanishing at `0`. -/
lemma sum_Icc_zero_eq_vendored (g : ℕ → ℝ) (hg : g 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, g k = ∑ k ∈ Finset.Icc 1 n, g k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hg, zero_add, ← Finset.Icc_add_one_left_eq_Ioc]
  simp only [zero_add]

/-- **The Abel bridge.** For `F` of class `C¹` vanishing outside `[c, d]`, `1 < c ≤ d`:
`Σ_{n ≤ d+1} F(n) Λ(n) − ∫₁^{d+1} F = −∫₁^{d+1} errP(t) F′(t) dt`.
Proof path: turns the primes-minus-pole part of the Weil form's far pairing into a reader of `ψ(t) − t`. -/
theorem sum_vonMangoldt_sub_integral_vendored (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {c d : ℝ} (hc : 1 < c) (hcd : c ≤ d)
    (hsupp : ∀ t : ℝ, t ∉ Icc c d → F t = 0) :
    (∑ k ∈ Finset.Icc 1 ⌊d + 1⌋₊, F k * Λ k) - ∫ t in (1 : ℝ)..(d + 1), F t
      = -∫ t in (1 : ℝ)..(d + 1), errP t * deriv F t := by
  set D : ℝ := d + 1 with hD
  have h1D : (1 : ℝ) ≤ D := by rw [hD]; linarith
  have hFD : F D = 0 := hsupp D (fun h => by have := h.2; rw [hD] at this; linarith)
  have hF1 : F 1 = 0 := hsupp 1 (fun h => by have := h.1; linarith)
  have hdc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hdiff : ∀ t : ℝ, HasDerivAt F (deriv F t) t := fun t =>
    ((hF.differentiable one_ne_zero).differentiableAt).hasDerivAt
  -- Abel summation for the prime sum
  have habel := sum_mul_eq_sub_integral_mul₀ (f := F) (fun k : ℕ => (Λ k : ℝ)) (by simp) D
    (fun t _ => (hF.differentiable one_ne_zero).differentiableAt) hdc.integrableOn_Icc
  rw [hFD, zero_mul, zero_sub] at habel
  have hsumL : ∑ k ∈ Finset.Icc 0 ⌊D⌋₊, F k * Λ k = ∑ k ∈ Finset.Icc 1 ⌊D⌋₊, F k * Λ k :=
    sum_Icc_zero_eq_vendored (fun k => F k * Λ k) (by simp) _
  have hpsi : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (Λ k : ℝ) = errP t + t := by
    intro t
    rw [sum_Icc_zero_eq_vendored (fun k => (Λ k : ℝ)) (by simp)]
    unfold errP
    ring
  rw [hsumL] at habel
  simp only [hpsi] at habel
  -- integration by parts for the integral of `F`
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 : ℝ)) (b := D)
    (u := F) (v := fun t => t) (u' := deriv F) (v' := fun _ => (1 : ℝ))
    (fun t _ => hdiff t) (fun t _ => hasDerivAt_id t)
    (hdc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  simp only [mul_one, hFD, hF1, zero_mul, sub_zero, zero_sub] at hibp
  -- the two integrals
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv F) (s := Icc (1 : ℝ) D)
    hdc.continuousOn
  have hiE : IntervalIntegrable (fun t => deriv F t * errP t) volume 1 D := by
    refine intervalIntegrable_of_bound_vendored (hdc.measurable.mul measurable_errP_vendored) h1D
      (B := M * (D ^ 2 + 1)) (fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    have hMt : |deriv F t| ≤ M := by simpa using hM t ⟨ht.1.le, ht.2⟩
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hMt
    show |deriv F t * errP t| ≤ M * (D ^ 2 + 1)
    rw [abs_mul]
    refine mul_le_mul hMt ((abs_errP_le_vendored ht0).trans ?_) (abs_nonneg _) hM0
    have : t ^ 2 ≤ D ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  have hiT : IntervalIntegrable (fun t => deriv F t * t) volume 1 D :=
    (hdc.mul continuous_id).intervalIntegrable _ _
  have hsplit : ∫ t in Ioc (1 : ℝ) D, deriv F t * (errP t + t)
      = (∫ t in (1 : ℝ)..D, deriv F t * errP t) + ∫ t in (1 : ℝ)..D, deriv F t * t := by
    rw [← intervalIntegral.integral_of_le h1D, ← intervalIntegral.integral_add hiE hiT]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  rw [hsplit] at habel
  have hcomm : ∫ t in (1 : ℝ)..D, errP t * deriv F t = ∫ t in (1 : ℝ)..D, deriv F t * errP t :=
    intervalIntegral.integral_congr (fun t _ => mul_comm _ _)
  rw [habel, hibp, hcomm]
  ring

/-- **The Abel bridge with an explicit derivative.** If `F` has derivative `F′` at every point of `[1, D]`, `F′` is
continuous there, and `F(1) = F(D) = 0`, then `Σ_{n ≤ D} F(n) Λ(n) − ∫₁^D F = −∫₁^D errP(t) F′(t) dt`.
Proof path: the form the far pairing's kernel `t^(-1/2) X(log t)` needs (it is only differentiable for `t > 0`). -/
theorem sum_vonMangoldt_sub_integral_of_hasDerivAt_vendored (F F' : ℝ → ℝ) {D : ℝ} (h1D : 1 ≤ D)
    (hd : ∀ t ∈ Icc (1 : ℝ) D, HasDerivAt F (F' t) t) (hc : ContinuousOn F' (Icc (1 : ℝ) D))
    (hF'm : Measurable F') (hF1 : F 1 = 0) (hFD : F D = 0) :
    (∑ k ∈ Finset.Icc 1 ⌊D⌋₊, F k * Λ k) - ∫ t in (1 : ℝ)..D, F t
      = -∫ t in (1 : ℝ)..D, errP t * F' t := by
  have hderiv : ∀ t ∈ Icc (1 : ℝ) D, deriv F t = F' t := fun t ht => (hd t ht).deriv
  -- Abel summation for the prime sum
  have habel := sum_mul_eq_sub_integral_mul₀ (f := F) (fun k : ℕ => (Λ k : ℝ)) (by simp) D
    (fun t ht => (hd t ht).differentiableAt)
    ((hc.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc)
  rw [hFD, zero_mul, zero_sub] at habel
  have hsumL : ∑ k ∈ Finset.Icc 0 ⌊D⌋₊, F k * Λ k = ∑ k ∈ Finset.Icc 1 ⌊D⌋₊, F k * Λ k :=
    sum_Icc_zero_eq_vendored (fun k => F k * Λ k) (by simp) _
  have hpsi : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (Λ k : ℝ) = errP t + t := by
    intro t
    rw [sum_Icc_zero_eq_vendored (fun k => (Λ k : ℝ)) (by simp)]
    unfold errP
    ring
  rw [hsumL] at habel
  simp only [hpsi] at habel
  have hcongr : ∫ t in Ioc (1 : ℝ) D, deriv F t * (errP t + t) = ∫ t in Ioc (1 : ℝ) D, F' t * (errP t + t) :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => by rw [hderiv t ⟨ht.1.le, ht.2⟩])
  rw [hcongr] at habel
  -- integration by parts for the integral of `F`
  have hiF' : IntervalIntegrable F' volume 1 D := hc.intervalIntegrable_of_Icc h1D
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 : ℝ)) (b := D)
    (u := F) (v := fun t => t) (u' := F') (v' := fun _ => (1 : ℝ))
    (fun t ht => hd t (by rwa [Set.uIcc_of_le h1D] at ht)) (fun t _ => hasDerivAt_id t)
    hiF' (continuous_const.intervalIntegrable _ _)
  simp only [mul_one, hFD, hF1, zero_mul, sub_zero, zero_sub] at hibp
  -- the two integrals
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := F') (s := Icc (1 : ℝ) D) hc
  have hiE : IntervalIntegrable (fun t => F' t * errP t) volume 1 D := by
    refine intervalIntegrable_of_bound_vendored (hF'm.mul measurable_errP_vendored) h1D
      (B := M * (D ^ 2 + 1)) (fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    have hMt : |F' t| ≤ M := by simpa using hM t ⟨ht.1.le, ht.2⟩
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hMt
    show |F' t * errP t| ≤ M * (D ^ 2 + 1)
    rw [abs_mul]
    refine mul_le_mul hMt ((abs_errP_le_vendored ht0).trans ?_) (abs_nonneg _) hM0
    have : t ^ 2 ≤ D ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  have hiT : IntervalIntegrable (fun t => F' t * t) volume 1 D :=
    (hc.mul continuousOn_id).intervalIntegrable_of_Icc h1D
  have hsplit : ∫ t in Ioc (1 : ℝ) D, F' t * (errP t + t)
      = (∫ t in (1 : ℝ)..D, F' t * errP t) + ∫ t in (1 : ℝ)..D, F' t * t := by
    rw [← intervalIntegral.integral_of_le h1D, ← intervalIntegral.integral_add hiE hiT]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    ring
  rw [hsplit] at habel
  have hcomm : ∫ t in (1 : ℝ)..D, errP t * F' t = ∫ t in (1 : ℝ)..D, F' t * errP t :=
    intervalIntegral.integral_congr (fun t _ => mul_comm _ _)
  rw [habel, hibp, hcomm]
  ring

end RH.OneSided
