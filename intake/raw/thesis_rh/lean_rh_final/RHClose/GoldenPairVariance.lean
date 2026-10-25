import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# GoldenPairVariance -- variance as the complete squared endpoint wave

For a probability measure and a real `L²` function, the full ordered-pair
integral of the squared difference is exactly twice the variance.  This is the
measure-theoretic normalization needed after the pointwise four-Weyl-channel
identity in `GoldenWeylVarianceDensity`.

The complete-pair theorem is generic, and a real-line corollary restricts it
to the endpoint orientation `x < y`.  This file does not perform the midpoint
change of variables from `u > 0`, identify the Pólya measure, construct a
finite packing, prove the Pólya gap, or prove RH.
-/

namespace RHClose.GoldenPairVariance

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete squared endpoint wave is integrable whenever the endpoint
function belongs to `L²` of a probability measure. -/
theorem pairSq_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun z : Ω × Ω ↦ (f z.1 - f z.2) ^ 2) (μ.prod μ) := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hfst : Integrable (fun z : Ω × Ω ↦ f z.1 ^ 2) (μ.prod μ) :=
    hf2.comp_fst μ
  have hsnd : Integrable (fun z : Ω × Ω ↦ f z.2 ^ 2) (μ.prod μ) :=
    hf2.comp_snd μ
  have hcross : Integrable (fun z : Ω × Ω ↦ f z.1 * f z.2) (μ.prod μ) :=
    hf1.mul_prod hf1
  have hexpand : (fun z : Ω × Ω ↦ (f z.1 - f z.2) ^ 2) =
      fun z ↦ f z.1 ^ 2 - 2 * (f z.1 * f z.2) + f z.2 ^ 2 := by
    funext z
    ring
  rw [hexpand]
  exact (hfst.sub (hcross.const_mul 2)).add hsnd

/-- The full ordered-pair squared wave is exactly twice the variance. -/
theorem integral_pairSq_eq_two_variance (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ z : Ω × Ω, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ)) =
      2 * variance f μ := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hfst : Integrable (fun z : Ω × Ω ↦ f z.1 ^ 2) (μ.prod μ) :=
    hf2.comp_fst μ
  have hsnd : Integrable (fun z : Ω × Ω ↦ f z.2 ^ 2) (μ.prod μ) :=
    hf2.comp_snd μ
  have hcross : Integrable (fun z : Ω × Ω ↦ f z.1 * f z.2) (μ.prod μ) :=
    hf1.mul_prod hf1
  calc
    (∫ z : Ω × Ω, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ)) =
        ∫ z : Ω × Ω,
          (f z.1 ^ 2 - 2 * (f z.1 * f z.2) + f z.2 ^ 2) ∂(μ.prod μ) := by
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = (∫ z : Ω × Ω, f z.1 ^ 2 ∂(μ.prod μ)) -
          2 * (∫ z : Ω × Ω, f z.1 * f z.2 ∂(μ.prod μ)) +
          ∫ z : Ω × Ω, f z.2 ^ 2 ∂(μ.prod μ) := by
      calc
        (∫ z : Ω × Ω,
            f z.1 ^ 2 - 2 * (f z.1 * f z.2) + f z.2 ^ 2 ∂(μ.prod μ)) =
            (∫ z : Ω × Ω, f z.1 ^ 2 -
              2 * (f z.1 * f z.2) ∂(μ.prod μ)) +
              ∫ z : Ω × Ω, f z.2 ^ 2 ∂(μ.prod μ) := by
          exact integral_add (hfst.sub (hcross.const_mul 2)) hsnd
        _ = (∫ z : Ω × Ω, f z.1 ^ 2 ∂(μ.prod μ)) -
              (∫ z : Ω × Ω, 2 * (f z.1 * f z.2) ∂(μ.prod μ)) +
              ∫ z : Ω × Ω, f z.2 ^ 2 ∂(μ.prod μ) := by
          rw [integral_sub hfst (hcross.const_mul 2)]
        _ = (∫ z : Ω × Ω, f z.1 ^ 2 ∂(μ.prod μ)) -
              2 * (∫ z : Ω × Ω, f z.1 * f z.2 ∂(μ.prod μ)) +
              ∫ z : Ω × Ω, f z.2 ^ 2 ∂(μ.prod μ) := by
          rw [integral_const_mul]
    _ = 2 * ((∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) := by
      have hIfst : (∫ z : Ω × Ω, f z.1 ^ 2 ∂(μ.prod μ)) =
          ∫ x, f x ^ 2 ∂μ := by
        simpa using
          (integral_fun_fst (μ := μ) (ν := μ) (fun x : Ω ↦ f x ^ 2))
      have hIsnd : (∫ z : Ω × Ω, f z.2 ^ 2 ∂(μ.prod μ)) =
          ∫ x, f x ^ 2 ∂μ := by
        simpa using
          (integral_fun_snd (μ := μ) (ν := μ) (fun x : Ω ↦ f x ^ 2))
      have hIcross : (∫ z : Ω × Ω, f z.1 * f z.2 ∂(μ.prod μ)) =
          (∫ x, f x ∂μ) * ∫ x, f x ∂μ := by
        simpa using (integral_prod_mul (μ := μ) (ν := μ) f f)
      rw [hIfst, hIsnd, hIcross]
      ring
    _ = 2 * variance f μ := by
      simpa only [Pi.pow_apply] using congrArg (fun a : ℝ ↦ 2 * a)
        (variance_eq_sub hf).symm

/-- Fubini form of the same identity, matching the endpoint-wave notation. -/
theorem integral_integral_pairSq_eq_two_variance (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, ∫ y, (f x - f y) ^ 2 ∂μ ∂μ) = 2 * variance f μ := by
  rw [← integral_prod _ (pairSq_integrable μ hf)]
  exact integral_pairSq_eq_two_variance μ hf

/-- On the real line, one orientation of the complete endpoint wave already
equals the variance.  No atomlessness assumption is needed: the squared
difference vanishes identically on the diagonal. -/
theorem setIntegral_lt_pairSq_eq_variance (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    (∫ z : ℝ × ℝ in {z | z.1 < z.2},
        (f z.1 - f z.2) ^ 2 ∂(μ.prod μ)) = variance f μ := by
  let U : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let L : Set (ℝ × ℝ) := {z | z.2 < z.1}
  let g : ℝ × ℝ → ℝ := fun z ↦ (f z.1 - f z.2) ^ 2
  have hU : MeasurableSet U := by
    dsimp [U]
    exact measurableSet_lt measurable_fst measurable_snd
  have hL : MeasurableSet L := by
    dsimp [L]
    exact measurableSet_lt measurable_snd measurable_fst
  have hg : Integrable g (μ.prod μ) := pairSq_integrable μ hf
  have hswap : (∫ z, L.indicator g z ∂(μ.prod μ)) =
      ∫ z, U.indicator g z ∂(μ.prod μ) := by
    calc
      (∫ z, L.indicator g z ∂(μ.prod μ)) =
          ∫ z, U.indicator g z.swap ∂(μ.prod μ) := by
        apply integral_congr_ae
        filter_upwards with z
        by_cases h : z.2 < z.1
        · simp [U, L, g, h]
          ring
        · simp [U, L, g, h]
      _ = ∫ z, U.indicator g z ∂(μ.prod μ) :=
        integral_prod_swap (μ := μ) (ν := μ) (U.indicator g)
  have hsplit : g = fun z ↦ U.indicator g z + L.indicator g z := by
    funext z
    by_cases hu : z.1 < z.2
    · have hl : ¬z.2 < z.1 := not_lt_of_ge (le_of_lt hu)
      simp [U, L, hu, hl]
    · by_cases hl : z.2 < z.1
      · simp [U, L, hu, hl]
      · have hz : z.1 = z.2 := le_antisymm (le_of_not_gt hl) (le_of_not_gt hu)
        simp [U, L, g, hz]
  have hfull : (∫ z, g z ∂(μ.prod μ)) =
      2 * ∫ z, U.indicator g z ∂(μ.prod μ) := by
    calc
      (∫ z, g z ∂(μ.prod μ)) =
          ∫ z, U.indicator g z + L.indicator g z ∂(μ.prod μ) := by
        apply integral_congr_ae
        filter_upwards with z
        exact congrFun hsplit z
      _ = (∫ z, U.indicator g z ∂(μ.prod μ)) +
          ∫ z, L.indicator g z ∂(μ.prod μ) := by
        rw [integral_add (hg.indicator hU) (hg.indicator hL)]
      _ = 2 * ∫ z, U.indicator g z ∂(μ.prod μ) := by
        rw [hswap]
        ring
  have hpair := integral_pairSq_eq_two_variance μ hf
  change (∫ z, g z ∂(μ.prod μ)) = 2 * variance f μ at hpair
  have horiented : (∫ z, U.indicator g z ∂(μ.prod μ)) = variance f μ := by
    linarith
  calc
    (∫ z : ℝ × ℝ in {z | z.1 < z.2},
        (f z.1 - f z.2) ^ 2 ∂(μ.prod μ)) =
        ∫ z, U.indicator g z ∂(μ.prod μ) := by
      symm
      simpa only [U, g] using
        (integral_indicator hU (f := g))
    _ = variance f μ := horiented

#print axioms pairSq_integrable
#print axioms integral_pairSq_eq_two_variance
#print axioms integral_integral_pairSq_eq_two_variance
#print axioms setIntegral_lt_pairSq_eq_variance

end RHClose.GoldenPairVariance
