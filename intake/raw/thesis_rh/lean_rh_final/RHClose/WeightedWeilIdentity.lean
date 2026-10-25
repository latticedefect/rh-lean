import RHClose.WeightedJumpIdentity
import RiemannHypothesis.LevyBilinear

/-!
# Weighted Weil identity with its mixed remainder retained

For a compact even smooth `phi` and smooth even `f`, this file proves the
ground-state subtraction in the actual Weil form. The result retains
`weilFormBilinear x phi (phi*f^2)`; no null-vector equation is assumed.
The infinite archimedean series is justified by the existing summability
theorems, after cancellation of the diagonal mass in each term.

Search: `ground.state transform|weighted.?jump|Doob|Dirichlet form|detailed balance`
across `SpherePacking`, vendored Mathlib, `ClassicalRH`, `PrimeNumberTheoremAnd`,
`RiemannHypothesis`, and `RHClose`. This reduction stands on
`LevyBilinear.lean` (integrable exponential correlation terms, summability,
and the polarized Weil identity) and `WeightedJumpIdentity.lean` (the
integrated translated square). No new infinite-cutoff assertion is made.
-/

namespace RHClose.WeightedWeilIdentity

open MeasureTheory
open scoped ArithmeticFunction
open RiemannHypothesis
open RiemannHypothesis.LevyEnergy
open RiemannHypothesis.PairGramExpansion
open RHClose.WeightedJumpIdentity

/-- One exponential component of the weighted archimedean jump energy. -/
noncomputable def weightedLevyTerm (phi f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * weightedJump phi f u

/-- The archimedean weighted energy, with diagonal cancellation already performed. -/
noncomputable def weightedLevyEnergy (phi f : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, weightedLevyTerm phi f n

/-- The finite prime part of the weighted jump energy. -/
noncomputable def weightedPrimeEnergy (x : ℝ) (phi f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (Λ n / Real.sqrt (n : ℝ)) * weightedJump phi f (Real.log (n : ℝ))

/-- The finite prime energy after the same weighted ground-state subtraction. -/
theorem combEnergy_mul_sub_bilinear_eq_weightedJump
    {X : ℝ} {phi f : ℝ → ℝ} (hphi : IsWindow X phi) (hf : Continuous f) (x : ℝ) :
    combEnergy x (fun w => phi w * f w)
      - combEnergyBilinear x phi (fun w => phi w * f w ^ 2)
      = weightedPrimeEnergy x phi f := by
  unfold combEnergy combEnergyBilinear weightedPrimeEnergy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := sqSubAutocorr_sub_pairSubCrossCorr_eq_half_weightedJump hphi hf
    (Real.log (n : ℝ))
  linear_combination 2 * (Λ n / Real.sqrt (n : ℝ)) * h

/-- Exponentially damped bilinear correlations are integrable for windows.
The constant is arbitrary, so this lemma also applies before mass cancellation. -/
theorem integrableOn_bilinear_levyIntegrand {x : ℝ} (hx : 1 < x)
    {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂)
    {b : ℝ} (hb : 0 < b) (C : ℝ) :
    IntegrableOn (fun u : ℝ => 2 * Real.exp (-b * u) *
      (C - crossCorr g₁ g₂ u)) (Set.Ioi (0 : ℝ)) := by
  have hsum : IsWindow x (fun w => g₁ w + g₂ w) := by
    simpa using isWindow_pencil h₁ h₂ 1
  have hiS := integrableOn_levyIntegrand hx hsum hb (2 * C)
  have hi1 := integrableOn_levyIntegrand hx h₁ hb 0
  have hi2 := integrableOn_levyIntegrand hx h₂ hb 0
  refine (((hiS.sub hi1).sub hi2).const_mul (1 / 2)).congr ?_
  filter_upwards with u
  simp only [Pi.sub_apply]
  rw [crossCorr_eq_polar h₁ h₂]
  ring

/-- The weighted exponential term is the difference of the actual quadratic
and bilinear Lévy terms. Integrability is discharged from the window hypotheses. -/
theorem weightedLevyTerm_eq_sub {x : ℝ} (hx : 1 < x) {phi f : ℝ → ℝ}
    (hphi : IsWindow x phi) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : ∀ w, f (-w) = f w) (n : ℕ) :
    weightedLevyTerm phi f n = levyTerm (fun w => phi w * f w) n
      - levyTermBilinear phi (fun w => phi w * f w ^ 2) n := by
  have hg := isWindow_mul_right hphi hf heven
  have hh := isWindow_mul_right hphi (hf.pow 2) (fun w => by rw [heven])
  have hb : 0 < 2 * (n : ℝ) + 1 / 2 := by positivity
  have hiG := integrableOn_levyIntegrand hx hg hb (∫ w, (phi w * f w) ^ 2)
  have hiB := integrableOn_bilinear_levyIntegrand hx hphi hh hb
    (∫ w, phi w * (phi w * f w ^ 2))
  unfold weightedLevyTerm levyTerm levyTermBilinear
  rw [← integral_sub hiG hiB]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have h := sqSubAutocorr_sub_pairSubCrossCorr_eq_half_weightedJump
    hphi hf.continuous u
  linear_combination -2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * h

/-- The weighted archimedean series is summable; this is not merely a formal `tsum`. -/
theorem summable_weightedLevyTerm {x : ℝ} (hx : 1 < x) {phi f : ℝ → ℝ}
    (hphi : IsWindow x phi) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : ∀ w, f (-w) = f w) : Summable (weightedLevyTerm phi f) := by
  have hg := isWindow_mul_right hphi hf heven
  have hh := isWindow_mul_right hphi (hf.pow 2) (fun w => by rw [heven])
  exact ((summable_levyTerm hx hg).sub
    (summable_levyTermBilinear hx hphi hh)).congr
      (fun n => (weightedLevyTerm_eq_sub hx hphi hf heven n).symm)

/-- Sum the already cancelled terms using proved summability of both original legs. -/
theorem weightedLevyEnergy_eq_sub {x : ℝ} (hx : 1 < x) {phi f : ℝ → ℝ}
    (hphi : IsWindow x phi) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : ∀ w, f (-w) = f w) :
    weightedLevyEnergy phi f = levyEnergy (fun w => phi w * f w)
      - levyEnergyBilinear phi (fun w => phi w * f w ^ 2) := by
  have hg := isWindow_mul_right hphi hf heven
  have hh := isWindow_mul_right hphi (hf.pow 2) (fun w => by rw [heven])
  unfold weightedLevyEnergy levyEnergy levyEnergyBilinear
  rw [tsum_congr (weightedLevyTerm_eq_sub hx hphi hf heven)]
  exact (summable_levyTerm hx hg).tsum_sub (summable_levyTermBilinear hx hphi hh)

/-- The exact weighted identity for the compact-window Weil form. The mixed remainder
is present explicitly and must be controlled in any later noncompact Pólya limit. -/
theorem weilForm_mul_eq_weighted_with_remainder {x : ℝ} (hx : 1 < x)
    {phi f : ℝ → ℝ} (hphi : IsWindow x phi)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (heven : ∀ w, f (-w) = f w) :
    weilForm x (fun w => phi w * f w)
      = weightedLevyEnergy phi f + weightedPrimeEnergy x phi f
        + 2 * poleMoment (fun w => phi w * f w) ^ 2
        - 2 * poleMoment phi * poleMoment (fun w => phi w * f w ^ 2)
        + PairGram.weilFormBilinear x phi (fun w => phi w * f w ^ 2) := by
  have hg := isWindow_mul_right hphi hf heven
  have hh := isWindow_mul_right hphi (hf.pow 2) (fun w => by rw [heven])
  have hG := weilForm_eq_ground_state x hx _ hg
  have hB := weilFormBilinear_eq_ground_state hx hphi hh
  have hL := weightedLevyEnergy_eq_sub hx hphi hf heven
  have hP := combEnergy_mul_sub_bilinear_eq_weightedJump hphi hf.continuous x
  change combEnergy x (fun w => phi w * f w)
    - combEnergyBilinear x phi (fun w => phi w * f w ^ 2)
    = weightedPrimeEnergy x phi f at hP
  have hmass : (∫ w, (phi w * f w) ^ 2) = ∫ w, phi w * (phi w * f w ^ 2) := by
    apply integral_congr_ae
    filter_upwards with w
    ring
  rw [hmass] at hG
  linear_combination hG - hB - hL + hP

/-- Nonnegative weights make every translated square nonnegative. -/
theorem weightedJump_nonneg (phi f : ℝ → ℝ) (hphi : ∀ w, 0 ≤ phi w) (u : ℝ) :
    0 ≤ weightedJump phi f u := by
  apply integral_nonneg
  intro w
  exact mul_nonneg (mul_nonneg (hphi w) (hphi (w + u))) (sq_nonneg _)

/-- Nonnegativity of the weighted archimedean energy. Its summability under the
window hypotheses is supplied separately by `summable_weightedLevyTerm`. -/
theorem weightedLevyEnergy_nonneg (phi f : ℝ → ℝ) (hphi : ∀ w, 0 ≤ phi w) :
    0 ≤ weightedLevyEnergy phi f := by
  apply tsum_nonneg
  intro n
  apply setIntegral_nonneg measurableSet_Ioi
  intro u _
  exact mul_nonneg (Real.exp_pos _).le (weightedJump_nonneg phi f hphi u)

/-- Nonnegativity of the finite weighted prime energy. -/
theorem weightedPrimeEnergy_nonneg (x : ℝ) (phi f : ℝ → ℝ) (hphi : ∀ w, 0 ≤ phi w) :
    0 ≤ weightedPrimeEnergy x phi f := by
  apply Finset.sum_nonneg
  intro n _
  exact mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (weightedJump_nonneg phi f hphi _)

end RHClose.WeightedWeilIdentity
