import RHClose.PolyaWeightedIdentity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normal contractions of the full Pólya jump energy

Let `η : ℝ → ℝ` be `1`-Lipschitz with `η 0 = 0`.  The elementary bound

```text
  |η(a) - η(b)|² ≤ |a - b|²
```

contracts every Pólya weighted jump.  For a smooth compact window `f`, the
composition `η ∘ f` remains continuous and compactly supported, although it
need not remain smooth.  Domination by the already proved full energy of `f`
then supplies translation integrability and summability of both the Lévy and
prime components for `η ∘ f`.

This proves the Markov normal-contraction property on the demonstrated
finite-energy domain.  It does not by itself prove closability, construct a
closed Dirichlet form, or construct a Markov semigroup.
-/

namespace RHClose.PolyaContraction

open MeasureTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RiemannHypothesis.PairGramExpansion
open RHClose.WeightedJumpIdentity RHClose.WeightedWeilIdentity
open RHClose.PolyaWeightedJumpLimit
open RHClose.PolyaLevyEnergyLimit RHClose.PolyaPrimeEnergyLimit
open RHClose.PolyaWeightedIdentity

/-- A Lipschitz normal contraction composed with a continuous function is
continuous. -/
theorem normalContraction_continuous {η f : ℝ → ℝ} (hη : LipschitzWith 1 η)
    (hf : Continuous f) : Continuous (fun w => η (f w)) :=
  hη.continuous.comp hf

/-- The condition `η 0 = 0` preserves compact support under composition. -/
theorem normalContraction_hasCompactSupport {η f : ℝ → ℝ}
    (hη0 : η 0 = 0) (hf : HasCompactSupport f) :
    HasCompactSupport (fun w => η (f w)) := by
  simpa only [Function.comp_def] using hf.comp_left (g := η) hη0

/-- The square-difference inequality for a real-valued normal contraction. -/
theorem normalContraction_sq_sub_le {η : ℝ → ℝ} (hη : LipschitzWith 1 η)
    (a b : ℝ) : (η a - η b) ^ 2 ≤ (a - b) ^ 2 := by
  rw [sq_le_sq]
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hη.dist_le_mul a b

/-- For continuous `f`, its full Pólya weighted jump is a strongly measurable
function of the translation parameter. -/
theorem weightedJump_stronglyMeasurable {f : ℝ → ℝ} (hf : Continuous f) :
    StronglyMeasurable (fun u => weightedJump Phi f u) := by
  unfold weightedJump
  have hPhi : Continuous Phi := polya_smooth.continuous
  have hjoint : Continuous (Function.uncurry (fun u w : ℝ =>
      Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2)) := by
    fun_prop
  exact hjoint.stronglyMeasurable.integral_prod_right

/-- A normal contraction of a window has an integrable weighted jump at every
fixed translation, despite the possible loss of smoothness. -/
theorem weightedJump_normalContraction_integrable {x : ℝ} {f η : ℝ → ℝ}
    (hf : IsWindow x f) (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) (u : ℝ) :
    Integrable (fun w =>
      Phi w * Phi (w + u) * (η (f w) - η (f (w + u))) ^ 2) := by
  exact weightedJump_integrable
    (normalContraction_continuous hη hf.smooth.continuous)
    (normalContraction_hasCompactSupport hη0 (isWindow_hasCompactSupport hf)) u

/-- Every fixed Pólya weighted jump decreases under a normal contraction. -/
theorem weightedJump_normalContraction_le {x : ℝ} {f η : ℝ → ℝ}
    (hf : IsWindow x f) (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) (u : ℝ) :
    weightedJump Phi (fun w => η (f w)) u ≤ weightedJump Phi f u := by
  unfold weightedJump
  apply integral_mono
  · exact weightedJump_normalContraction_integrable hf hη hη0 u
  · exact weightedJump_integrable hf.smooth.continuous
      (isWindow_hasCompactSupport hf) u
  · intro w
    apply mul_le_mul_of_nonneg_left (normalContraction_sq_sub_le hη _ _)
    exact mul_nonneg (RHClose.PhiPositivity.phiNonneg_holds w)
      (RHClose.PhiPositivity.phiNonneg_holds (w + u))

private theorem normalContraction_weightedJump_nonneg
    {η f : ℝ → ℝ} (u : ℝ) :
    0 ≤ weightedJump Phi (fun w => η (f w)) u :=
  weightedJump_nonneg Phi _ RHClose.PhiPositivity.phiNonneg_holds u

/-- Each exponentially weighted translation integrand for `η ∘ f` is
integrable on the positive half-line by domination by the integrand for `f`. -/
theorem fullWeightedLevyIntegrand_normalContraction_integrableOn
    {x : ℝ} (hx : 1 < x) {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) (k : ℕ) :
    IntegrableOn
      (fun u : ℝ => Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) *
        weightedJump Phi (fun w => η (f w)) u) (Set.Ioi (0 : ℝ)) := by
  have hcomp : Continuous (fun w => η (f w)) :=
    normalContraction_continuous hη hf.smooth.continuous
  have hmeasJump : StronglyMeasurable
      (fun u => weightedJump Phi (fun w => η (f w)) u) :=
    weightedJump_stronglyMeasurable hcomp
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) *
        weightedJump Phi (fun w => η (f w)) u)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    exact ((by fun_prop : Continuous
      (fun u : ℝ => Real.exp (-(2 * (k : ℝ) + 1 / 2) * u))).stronglyMeasurable.mul
        hmeasJump).aestronglyMeasurable.restrict
  refine Integrable.mono'
    (fullWeightedLevyIntegrand_integrableOn hx hf k) hmeas ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact mul_le_mul_of_nonneg_left
      (weightedJump_normalContraction_le hf hη hη0 u) (Real.exp_pos _).le
  · exact mul_nonneg (Real.exp_pos _).le
      (normalContraction_weightedJump_nonneg u)

/-- Each full weighted Lévy component decreases under a normal contraction. -/
theorem fullWeightedLevyTerm_normalContraction_le
    {x : ℝ} (hx : 1 < x) {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) (k : ℕ) :
    fullWeightedLevyTerm (fun w => η (f w)) k ≤ fullWeightedLevyTerm f k := by
  unfold fullWeightedLevyTerm
  apply setIntegral_mono
  · exact fullWeightedLevyIntegrand_normalContraction_integrableOn
      hx hf hη hη0 k
  · exact fullWeightedLevyIntegrand_integrableOn hx hf k
  · intro u
    exact mul_le_mul_of_nonneg_left
      (weightedJump_normalContraction_le hf hη hη0 u) (Real.exp_pos _).le

private theorem fullWeightedLevyTerm_normalContraction_nonneg
    {f η : ℝ → ℝ} (k : ℕ) :
    0 ≤ fullWeightedLevyTerm (fun w => η (f w)) k := by
  unfold fullWeightedLevyTerm
  apply setIntegral_nonneg measurableSet_Ioi
  intro u _
  exact mul_nonneg (Real.exp_pos _).le
    (normalContraction_weightedJump_nonneg u)

/-- The full weighted Lévy series for `η ∘ f` is summable by termwise
domination by the already summable series for `f`. -/
theorem summable_fullWeightedLevyTerm_normalContraction
    {x : ℝ} (hx : 1 < x) {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) :
    Summable (fullWeightedLevyTerm (fun w => η (f w))) := by
  apply Summable.of_norm_bounded (summable_fullWeightedLevyTerm hx hf)
  intro k
  rw [Real.norm_eq_abs,
    abs_of_nonneg (fullWeightedLevyTerm_normalContraction_nonneg k)]
  exact fullWeightedLevyTerm_normalContraction_le hx hf hη hη0 k

/-- Each full weighted prime component decreases under a normal contraction. -/
theorem fullWeightedPrimeTerm_normalContraction_le
    {x : ℝ} {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) (k : ℕ) :
    fullWeightedPrimeTerm (fun w => η (f w)) k ≤ fullWeightedPrimeTerm f k := by
  unfold fullWeightedPrimeTerm
  apply mul_le_mul_of_nonneg_left
    (weightedJump_normalContraction_le hf hη hη0 _)
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- The full weighted prime series for `η ∘ f` is summable by termwise
domination by the already summable series for `f`. -/
theorem summable_fullWeightedPrimeTerm_normalContraction
    {x : ℝ} (hx : 1 < x) {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) :
    Summable (fullWeightedPrimeTerm (fun w => η (f w))) := by
  apply Summable.of_norm_bounded (summable_fullWeightedPrimeTerm hx hf)
  intro k
  rw [Real.norm_eq_abs,
    abs_of_nonneg (fullWeightedPrimeTerm_nonneg (fun w => η (f w)) k)]
  exact fullWeightedPrimeTerm_normalContraction_le hf hη hη0 k

/-- The full weighted Lévy energy decreases under a normal contraction. -/
theorem fullWeightedLevyEnergy_normalContraction_le
    {x : ℝ} (hx : 1 < x) {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) :
    fullWeightedLevyEnergy (fun w => η (f w)) ≤ fullWeightedLevyEnergy f := by
  unfold fullWeightedLevyEnergy
  exact Summable.tsum_le_tsum
    (fun k => fullWeightedLevyTerm_normalContraction_le hx hf hη hη0 k)
    (summable_fullWeightedLevyTerm_normalContraction hx hf hη hη0)
    (summable_fullWeightedLevyTerm hx hf)

/-- The full weighted prime energy decreases under a normal contraction. -/
theorem fullWeightedPrimeEnergy_normalContraction_le
    {x : ℝ} (hx : 1 < x) {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) :
    fullWeightedPrimeEnergy (fun w => η (f w)) ≤ fullWeightedPrimeEnergy f := by
  unfold fullWeightedPrimeEnergy
  exact Summable.tsum_le_tsum
    (fun k => fullWeightedPrimeTerm_normalContraction_le hf hη hη0 k)
    (summable_fullWeightedPrimeTerm_normalContraction hx hf hη hη0)
    (summable_fullWeightedPrimeTerm hx hf)

/-- The actual full Pólya weighted energy has the Markov normal-contraction
property on the proved compact-window finite-energy domain. -/
theorem polyaWeightedEnergy_normalContraction_le
    {x : ℝ} (hx : 1 < x) {f η : ℝ → ℝ} (hf : IsWindow x f)
    (hη : LipschitzWith 1 η) (hη0 : η 0 = 0) :
    polyaWeightedEnergy (fun w => η (f w)) ≤ polyaWeightedEnergy f := by
  unfold polyaWeightedEnergy
  exact add_le_add
    (fullWeightedLevyEnergy_normalContraction_le hx hf hη hη0)
    (fullWeightedPrimeEnergy_normalContraction_le hx hf hη hη0)

#print axioms normalContraction_continuous
#print axioms normalContraction_hasCompactSupport
#print axioms normalContraction_sq_sub_le
#print axioms weightedJump_stronglyMeasurable
#print axioms weightedJump_normalContraction_integrable
#print axioms weightedJump_normalContraction_le
#print axioms fullWeightedLevyIntegrand_normalContraction_integrableOn
#print axioms fullWeightedLevyTerm_normalContraction_le
#print axioms summable_fullWeightedLevyTerm_normalContraction
#print axioms fullWeightedPrimeTerm_normalContraction_le
#print axioms summable_fullWeightedPrimeTerm_normalContraction
#print axioms fullWeightedLevyEnergy_normalContraction_le
#print axioms fullWeightedPrimeEnergy_normalContraction_le
#print axioms polyaWeightedEnergy_normalContraction_le

end RHClose.PolyaContraction
