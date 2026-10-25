import RHClose.GoldenWeylPhotonSpinor
import RHClose.GoldenPairVariance
import RHClose.PolyaProbability

/-!
# GoldenWeylVarianceDensity -- the four Weyl channels are the Pólya pair density

This file identifies the exact continuum target of the golden involution tower.
For midpoint/displacement coordinates

`x = t - u/2`, `y = t + u/2`,

the product of the two normalized Pólya endpoint densities is controlled by
the same throat-plus-ratio mass that occurs in the four Weyl channels:

`rho(x) * rho(y) / 8 = Phi(x) * Phi(y) * (cosh(t) + cosh(u/2))`.

Consequently, whenever the common base amplitude has square
`Phi(x) * Phi(y) * jump^2`, its normalized four-channel norm square is exactly
`rho(x) * rho(y) * jump^2 / 8`.

The final section composes this pointwise identity with the existing Pólya
probability measure and oriented-pair variance theorem.  It proves that the
four channels, written directly in endpoint coordinates and integrated over
`x < y`, carry exactly `variance / 8`.  It does not construct the finite
packing that realizes these channels, prove the energy comparison, or prove
RH.
-/

namespace RHClose.GoldenWeylVarianceDensity

noncomputable section

/-- The normalized endpoint density attached to a kernel `phi`.  At
`phi = RiemannHypothesis.PolyaKernel.Phi`, this is definitionally the same
formula as `RHClose.PolyaProbability.polyaDensity`, while this generic form
does not import the heavy probability-measure layer. -/
def endpointDensity (phi : ℝ → ℝ) (w : ℝ) : ℝ :=
  4 * Real.cosh (w / 2) * phi w

/-- The elementary midpoint identity behind the four-channel split. -/
theorem two_mul_cosh_midpoint_product (t u : ℝ) :
    2 * Real.cosh ((t - u / 2) / 2) *
        Real.cosh ((t + u / 2) / 2) =
      Real.cosh t + Real.cosh (u / 2) := by
  have hx : (t - u / 2) / 2 = t / 2 - u / 4 := by ring
  have hy : (t + u / 2) / 2 = t / 2 + u / 4 := by ring
  have ht : t = 2 * (t / 2) := by ring
  have hu : u / 2 = 2 * (u / 4) := by ring
  rw [hx, hy, Real.cosh_sub, Real.cosh_add, ht, hu,
    Real.cosh_two_mul, Real.cosh_two_mul]
  have ha := Real.cosh_sq_sub_sinh_sq (t / 2)
  have hb := Real.cosh_sq_sub_sinh_sq (u / 4)
  have ha' : Real.sinh (t / 2) ^ 2 = Real.cosh (t / 2) ^ 2 - 1 := by
    linarith
  have hb' : Real.sinh (u / 4) ^ 2 = Real.cosh (u / 4) ^ 2 - 1 := by
    linarith
  ring_nf at ha' hb' ⊢
  rw [ha', hb']
  ring

/-- In midpoint coordinates the product Pólya density is exactly eight times
the `Phi x * Phi y` carrier multiplied by the Weyl sector mass. -/
theorem endpointDensity_midpoint_product (phi : ℝ → ℝ) (t u : ℝ) :
    endpointDensity phi (t - u / 2) *
        endpointDensity phi (t + u / 2) / 8 =
      phi (t - u / 2) * phi (t + u / 2) *
        (Real.cosh t + Real.cosh (u / 2)) := by
  unfold endpointDensity
  rw [← two_mul_cosh_midpoint_product t u]
  ring

/-- The literal midpoint jump amplitude used by the packing carrier, written
locally so this algebraic module remains independent of the global wave. -/
def midpointVarianceBase (phi f : ℝ → ℝ) (t u : ℝ) : ℝ :=
  Real.sqrt (phi (t - u / 2) * phi (t + u / 2)) *
    (f (t + u / 2) - f (t - u / 2))

/-- For a nonnegative kernel, the literal midpoint base has exactly the
required endpoint-carrier square. -/
theorem midpointVarianceBase_sq (phi f : ℝ → ℝ)
    (hphi : ∀ w, 0 ≤ phi w) (t u : ℝ) :
    midpointVarianceBase phi f t u ^ 2 =
      phi (t - u / 2) * phi (t + u / 2) *
        (f (t + u / 2) - f (t - u / 2)) ^ 2 := by
  unfold midpointVarianceBase
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (hphi _) (hphi _))]

/-- The exact pointwise stitch: any base whose square is the Pólya endpoint
carrier times `jump^2` has four-channel norm equal to one eighth of the
ordered-pair probability density. -/
theorem normalized_fourChannel_eq_endpointDensity
    (phi : ℝ → ℝ) (base jump t u : ℝ)
    (hbase : base ^ 2 =
      phi (t - u / 2) * phi (t + u / 2) * jump ^ 2) :
    (base / Real.sqrt 2 * Real.exp (t / 2)) ^ 2 +
        (base / Real.sqrt 2 * Real.exp (-u / 4)) ^ 2 +
        (base / Real.sqrt 2 * Real.exp (u / 4)) ^ 2 +
        (base / Real.sqrt 2 * Real.exp (-t / 2)) ^ 2 =
      endpointDensity phi (t - u / 2) *
        endpointDensity phi (t + u / 2) * jump ^ 2 / 8 := by
  rw [RHClose.GoldenWeylPhotonSpinor.normalized_fourChannel_midpoint_cosh,
    hbase]
  have hd := endpointDensity_midpoint_product phi t u
  calc
    phi (t - u / 2) * phi (t + u / 2) * jump ^ 2 *
          (Real.cosh t + Real.cosh (u / 2)) =
        (phi (t - u / 2) * phi (t + u / 2) *
          (Real.cosh t + Real.cosh (u / 2))) * jump ^ 2 := by ring
    _ = (endpointDensity phi (t - u / 2) *
          endpointDensity phi (t + u / 2) / 8) * jump ^ 2 := by
      rw [hd]
    _ = endpointDensity phi (t - u / 2) *
          endpointDensity phi (t + u / 2) * jump ^ 2 / 8 := by ring

/-- The assumption-free concrete version for the literal midpoint jump.  The
only input is pointwise nonnegativity of the endpoint kernel. -/
theorem midpointVariance_fourChannel_eq_endpointDensity
    (phi f : ℝ → ℝ) (hphi : ∀ w, 0 ≤ phi w) (t u : ℝ) :
    (midpointVarianceBase phi f t u / Real.sqrt 2 *
          Real.exp (t / 2)) ^ 2 +
        (midpointVarianceBase phi f t u / Real.sqrt 2 *
          Real.exp (-u / 4)) ^ 2 +
        (midpointVarianceBase phi f t u / Real.sqrt 2 *
          Real.exp (u / 4)) ^ 2 +
        (midpointVarianceBase phi f t u / Real.sqrt 2 *
          Real.exp (-t / 2)) ^ 2 =
      endpointDensity phi (t - u / 2) *
        endpointDensity phi (t + u / 2) *
          (f (t + u / 2) - f (t - u / 2)) ^ 2 / 8 :=
  normalized_fourChannel_eq_endpointDensity phi
    (midpointVarianceBase phi f t u)
    (f (t + u / 2) - f (t - u / 2)) t u
    (midpointVarianceBase_sq phi f hphi t u)

/-! ## The existing Pólya measure and oriented-pair variance close the integral -/

open MeasureTheory ProbabilityTheory Filter
open RHClose.PolyaProbability

/-- The generic endpoint density specializes definitionally to the normalized
Pólya probability density. -/
theorem endpointDensity_Phi_eq_polyaDensity (w : ℝ) :
    endpointDensity RiemannHypothesis.PolyaKernel.Phi w = polyaDensity w := by
  rfl

/-- The oriented endpoint-pair integral written against Lebesgue measure is
exactly the Pólya variance.  This is only a density rewrite of the already
proved `setIntegral_lt_pairSq_eq_variance`. -/
theorem oriented_density_pairSq_eq_variance
    {f : ℝ → ℝ} (hf : MemLp f 2 polyaMeasure) :
    (∫ z : ℝ × ℝ in {z | z.1 < z.2},
        polyaDensity z.1 * polyaDensity z.2 *
          (f z.1 - f z.2) ^ 2 ∂(volume.prod volume)) =
      variance f polyaMeasure := by
  have hρ : Measurable (fun w : ℝ => ENNReal.ofReal (polyaDensity w)) :=
    ENNReal.measurable_ofReal.comp polyaDensity_continuous.measurable
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hprod : polyaMeasure.prod polyaMeasure =
      (volume.prod volume).withDensity
        (fun z : ℝ × ℝ =>
          ENNReal.ofReal (polyaDensity z.1) *
            ENNReal.ofReal (polyaDensity z.2)) := by
    rw [polyaMeasure, MeasureTheory.prod_withDensity hρ hρ]
  have hpair := RHClose.GoldenPairVariance.setIntegral_lt_pairSq_eq_variance
    polyaMeasure hf
  rw [hprod] at hpair
  have hdensity : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (polyaDensity z.1) *
        ENNReal.ofReal (polyaDensity z.2)) :=
    (hρ.comp measurable_fst).mul (hρ.comp measurable_snd)
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    hdensity (Eventually.of_forall fun _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) _ hset] at hpair
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal,
    polyaDensity_nonneg, smul_eq_mul] using hpair

/-- The four Weyl-channel norm at an ordered endpoint pair.  Its midpoint and
displacement are derived from the endpoints, so no Jacobian or fitted scale is
hidden in the definition. -/
def endpointFourChannelNorm (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  let t := (z.1 + z.2) / 2
  let u := z.2 - z.1
  let base := midpointVarianceBase RiemannHypothesis.PolyaKernel.Phi f t u
  (base / Real.sqrt 2 * Real.exp (t / 2)) ^ 2 +
    (base / Real.sqrt 2 * Real.exp (-u / 4)) ^ 2 +
    (base / Real.sqrt 2 * Real.exp (u / 4)) ^ 2 +
    (base / Real.sqrt 2 * Real.exp (-t / 2)) ^ 2

/-- Pointwise, the endpoint-coordinate four-channel norm is one eighth of the
Pólya ordered-pair density. -/
theorem endpointFourChannelNorm_eq_density_pair (f : ℝ → ℝ) (z : ℝ × ℝ) :
    endpointFourChannelNorm f z =
      polyaDensity z.1 * polyaDensity z.2 *
        (f z.2 - f z.1) ^ 2 / 8 := by
  have h := midpointVariance_fourChannel_eq_endpointDensity
    RiemannHypothesis.PolyaKernel.Phi f
    RHClose.PhiPositivity.phiNonneg_holds
    ((z.1 + z.2) / 2) (z.2 - z.1)
  have hx : (z.1 + z.2) / 2 - (z.2 - z.1) / 2 = z.1 := by ring
  have hy : (z.1 + z.2) / 2 + (z.2 - z.1) / 2 = z.2 := by ring
  simpa only [endpointFourChannelNorm, hx, hy,
    endpointDensity_Phi_eq_polyaDensity] using h

/-- **Integrated golden normalization.**  One orientation of the complete
four-channel endpoint wave has norm exactly `variance / 8`. -/
theorem oriented_endpointFourChannelNorm_eq_eighth_variance
    {f : ℝ → ℝ} (hf : MemLp f 2 polyaMeasure) :
    (∫ z : ℝ × ℝ in {z | z.1 < z.2}, endpointFourChannelNorm f z
        ∂(volume.prod volume)) = variance f polyaMeasure / 8 := by
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  calc
    (∫ z : ℝ × ℝ in {z | z.1 < z.2}, endpointFourChannelNorm f z
        ∂(volume.prod volume)) =
        ∫ z : ℝ × ℝ in {z | z.1 < z.2},
          (polyaDensity z.1 * polyaDensity z.2 *
            (f z.1 - f z.2) ^ 2) / 8 ∂(volume.prod volume) := by
          apply setIntegral_congr_fun hset
          intro z _
          rw [endpointFourChannelNorm_eq_density_pair]
          congr 2
          ring
    _ = (∫ z : ℝ × ℝ in {z | z.1 < z.2},
          polyaDensity z.1 * polyaDensity z.2 *
            (f z.1 - f z.2) ^ 2 ∂(volume.prod volume)) / 8 := by
          rw [integral_div]
    _ = variance f polyaMeasure / 8 := by
          rw [oriented_density_pairSq_eq_variance hf]

#print axioms endpointDensity
#print axioms two_mul_cosh_midpoint_product
#print axioms endpointDensity_midpoint_product
#print axioms midpointVarianceBase
#print axioms midpointVarianceBase_sq
#print axioms normalized_fourChannel_eq_endpointDensity
#print axioms midpointVariance_fourChannel_eq_endpointDensity
#print axioms endpointDensity_Phi_eq_polyaDensity
#print axioms oriented_density_pairSq_eq_variance
#print axioms endpointFourChannelNorm_eq_density_pair
#print axioms oriented_endpointFourChannelNorm_eq_eighth_variance

end

end RHClose.GoldenWeylVarianceDensity
