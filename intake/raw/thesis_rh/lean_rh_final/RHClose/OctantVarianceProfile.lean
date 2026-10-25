import RHClose.OctantPolyaLimits

/-!
# OctantVarianceProfile -- the analytic half of `VarianceCovarianceApprox`

`OctantPolyaLimits.VarianceCovarianceApprox` asks, for each ε, for a compact
horizon profile whose Lebesgue covariance is ε-close to the Pólya variance,
together with eventual ε-agreement of the octant copy moment with the finite
horizon pair covariance.  The profile is canonical:

`polyaProfile R u = taper (2R) u * polyaDensity u`,

the Pólya density under the smooth taper of `RiemannHypothesis.TaperWindow`.
Its three compact-profile conditions and its covariance limit `R → ∞` are
proved here, so the variance input of the octant close becomes the single
arithmetic match `CanonicalCovarianceMatch` against this fixed profile.  The
copy moment is also identified with four times the canonical Hecke packet sum.
-/

namespace RHClose.OctantVarianceProfile

open Filter ProbabilityTheory MeasureTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.GoldenHorizonVarianceQuadrature
open RHClose.PolyaProbability
open RHClose.OctantDoubleCopyKrein
open RHClose.KreinThreeColorClose
open RHClose.OctantPolyaLimits

noncomputable section

/-- The canonical compact variance profile: the Pólya density under the smooth
taper of width `2R`. -/
def polyaProfile (R : ℝ) (u : ℝ) : ℝ :=
  taper (2 * R) u * polyaDensity u

/-- `polyaDensity` is smooth. -/
private theorem polyaDensity_contDiff : ContDiff ℝ (⊤ : ℕ∞) polyaDensity := by
  unfold polyaDensity
  exact (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.div_const 2))).mul polya_smooth

/-- `polyaProfile R` is smooth. -/
private theorem polyaProfile_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (polyaProfile R) := by
  unfold polyaProfile
  exact (taper_contDiff (2 * R)).mul polyaDensity_contDiff

/-- The taper of half-width `R` (i.e. `taper (2R)`) vanishes at both of its
own endpoints `±R` — one smooth-transition factor sits exactly at its zero
point `0`. -/
private theorem taper_two_mul_endpoints_zero (R : ℝ) :
    taper (2 * R) R = 0 ∧ taper (2 * R) (-R) = 0 := by
  refine ⟨?_, ?_⟩
  · unfold taper taperFactor1 taperFactor2
    have h0 : (2 * R / 2 - R) / taperδ = 0 := by ring
    rw [h0, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul]
  · unfold taper taperFactor1 taperFactor2
    have h0 : (2 * R / 2 + -R) / taperδ = 0 := by ring
    rw [h0, Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero]

/-- The canonical profile multiplied by any smooth factor `g` is a compact
horizon profile of half-width `R`. -/
private theorem polyaProfile_mul_compact (R : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    CompactHorizonProfile R (fun u ↦ polyaProfile R u * g u) := by
  obtain ⟨hzR, hzmR⟩ := taper_two_mul_endpoints_zero R
  have hFzero : ∀ u : ℝ, R < |u| → polyaProfile R u * g u = 0 := by
    intro u hu
    have ht : taper (2 * R) u = 0 := by
      apply taper_support (2 * R) u
      rwa [show 2 * R / 2 = R by ring]
    unfold polyaProfile
    rw [ht, zero_mul, zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul
      ((polyaProfile_contDiff R).mul hg)).of_le (by exact_mod_cast le_top)
  · apply Function.support_subset_iff'.mpr
    intro u hu
    have huR : R < |u| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      rw [lt_abs]
      rcases hu with hu | hu
      · right; linarith
      · left; exact hu
    simp only [horizonLebesgueProfile, hFzero u huR, mul_zero]
  · simp only [horizonLebesgueProfile]
    unfold polyaProfile
    rw [hzmR]
    ring
  · simp only [horizonLebesgueProfile]
    unfold polyaProfile
    rw [hzR]
    ring

/-- **The three compact-profile conditions** for the canonical profile against
a window. -/
theorem polyaProfile_compact {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) (R : ℝ) :
    CompactHorizonProfile R (polyaProfile R) ∧
      CompactHorizonProfile R (fun u ↦ polyaProfile R u * f u) ∧
      CompactHorizonProfile R (fun u ↦ polyaProfile R u * f u ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using polyaProfile_mul_compact R (g := fun _ : ℝ ↦ (1 : ℝ)) contDiff_const
  · exact polyaProfile_mul_compact R hf.smooth
  · exact polyaProfile_mul_compact R (hf.smooth.pow 2)

/-- The canonical profile times any factor vanishes off `Ioc (-R) R`: outside
`Icc (-R) R` from the taper's support, and at the left endpoint `-R` itself
from `taper_two_mul_endpoints_zero` (the point `Ioc` excludes). -/
private theorem polyaProfile_eq_zero_of_not_mem_Ioc (R : ℝ) {g : ℝ → ℝ} {u : ℝ}
    (hu : u ∉ Set.Ioc (-R) R) : polyaProfile R u * g u = 0 := by
  obtain ⟨hzR, hzmR⟩ := taper_two_mul_endpoints_zero R
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
  rcases hu with hu | hu
  · rcases hu.lt_or_eq with hlt | heq
    · have hgt : R < |u| := lt_of_lt_of_le (by linarith) (neg_le_abs u)
      have ht : taper (2 * R) u = 0 :=
        taper_support (2 * R) u (by rwa [show 2 * R / 2 = R by ring])
      unfold polyaProfile
      rw [ht, zero_mul, zero_mul]
    · rw [heq]
      unfold polyaProfile
      rw [hzmR, zero_mul, zero_mul]
  · have hgt : R < |u| := lt_of_lt_of_le hu (le_abs_self u)
    have ht : taper (2 * R) u = 0 :=
      taper_support (2 * R) u (by rwa [show 2 * R / 2 = R by ring])
    unfold polyaProfile
    rw [ht, zero_mul, zero_mul]

/-- The canonical-profile integrand is its own indicator over `Ioc (-R) R`. -/
private theorem polyaProfile_indicator_eq (R : ℝ) (g : ℝ → ℝ) :
    (fun u ↦ polyaProfile R u * g u) =
      Set.indicator (Set.Ioc (-R) R) (fun u ↦ polyaProfile R u * g u) := by
  funext u
  by_cases hu : u ∈ Set.Ioc (-R) R
  · rw [Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu, polyaProfile_eq_zero_of_not_mem_Ioc R hu]

/-- **The compact horizon integral of the canonical profile against a bounded
continuous factor tends to the Pólya-weighted integral** as the taper width
grows: dominated convergence, with `taper ≤ 1` and `polyaDensity * B` the
integrable envelope, and `taper_eq_one` giving the pointwise limit. -/
private theorem integral_Ioc_polyaProfile_tendsto {g : ℝ → ℝ} (hg : Continuous g)
    {B : ℝ} (hgB : ∀ u, |g u| ≤ B) :
    Tendsto (fun R : ℝ ↦ ∫ u in Set.Ioc (-R) R, polyaProfile R u * g u) atTop
      (nhds (∫ u, polyaDensity u * g u)) := by
  have key : Tendsto (fun R : ℝ ↦ ∫ u : ℝ, polyaProfile R u * g u) atTop
      (nhds (∫ u, polyaDensity u * g u)) := by
    have hbound_int : Integrable (fun u => polyaDensity u * B) :=
      polyaDensity_integrable.mul_const B
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => polyaDensity u * B) ?_ ?_ hbound_int ?_
    · filter_upwards with R
      have hcont : Continuous (fun u => polyaProfile R u * g u) := by
        unfold polyaProfile
        exact (((taper_contDiff (2 * R) (n := (⊤ : ℕ∞))).continuous).mul
          polyaDensity_continuous).mul hg
      exact hcont.aestronglyMeasurable
    · filter_upwards with R
      filter_upwards with u
      have h1 : |polyaProfile R u| ≤ polyaDensity u := by
        unfold polyaProfile
        rw [abs_mul, abs_of_nonneg (polyaDensity_nonneg u)]
        have h2 : |taper (2 * R) u| ≤ 1 := by
          rw [abs_of_nonneg (taper_nonneg _ _)]
          exact taper_le_one _ _
        calc |taper (2 * R) u| * polyaDensity u ≤ 1 * polyaDensity u :=
              mul_le_mul_of_nonneg_right h2 (polyaDensity_nonneg u)
          _ = polyaDensity u := one_mul _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1 (hgB u) (abs_nonneg _) (polyaDensity_nonneg u)
    · filter_upwards with u
      have heq : (fun R : ℝ ↦ polyaProfile R u * g u) =ᶠ[atTop]
          (fun _ : ℝ ↦ polyaDensity u * g u) := by
        filter_upwards [eventually_ge_atTop (|u| + taperδ)] with R hR
        have h1 : taper (2 * R) u = 1 := taper_eq_one (2 * R) u (by
          rw [show 2 * R / 2 - taperδ = R - taperδ by ring]
          linarith)
        unfold polyaProfile
        rw [h1, one_mul]
      exact Tendsto.congr' heq.symm tendsto_const_nhds
  refine key.congr' ?_
  filter_upwards with R
  conv_lhs => rw [polyaProfile_indicator_eq R g]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc]

/-- **The compact covariance of the canonical profile tends to the Pólya
variance** as the taper width grows. -/
theorem compactLebesgueCovariance_polyaProfile_tendsto {x : ℝ} {f : ℝ → ℝ}
    (hx : 1 < x) (hf : IsWindow x f) :
    Tendsto (fun R : ℝ ↦ compactLebesgueCovariance R (polyaProfile R) f) atTop
      (nhds (variance f polyaMeasure)) := by
  have hfsq : IsWindow x (fun w => f w ^ 2) := by
    refine ⟨hf.smooth.pow 2, fun w => by rw [hf.even], fun w hw => by
      rw [hf.support w hw]; norm_num⟩
  obtain ⟨B, hB⟩ := hf.smooth.continuous.bounded_above_of_compact_support
    (RiemannHypothesis.WindowL2.window_hasCompactSupport hf)
  obtain ⟨B2, hB2⟩ := hfsq.smooth.continuous.bounded_above_of_compact_support
    (RiemannHypothesis.WindowL2.window_hasCompactSupport hfsq)
  have h0 := integral_Ioc_polyaProfile_tendsto (g := fun _ : ℝ ↦ (1 : ℝ))
    continuous_const (B := 1) (fun u => by norm_num)
  have h1 := integral_Ioc_polyaProfile_tendsto (g := f) hf.smooth.continuous
    (B := B) (fun u => by simpa [Real.norm_eq_abs] using hB u)
  have h2 := integral_Ioc_polyaProfile_tendsto (g := fun u => f u ^ 2)
    (hf.smooth.continuous.pow 2) (B := B2) (fun u => by simpa [Real.norm_eq_abs] using hB2 u)
  have hmoments := (h2.mul h0).sub (h1.mul h1)
  have hgen : ∀ h : ℝ → ℝ, (∫ w, h w ∂ polyaMeasure) = ∫ w, polyaDensity w * h w := by
    intro h
    rw [polyaMeasure, integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_ofReal (polyaDensity_nonneg _), smul_eq_mul]
    · exact ENNReal.measurable_ofReal.comp polyaDensity_continuous.measurable
    · exact Eventually.of_forall fun w => ENNReal.ofReal_lt_top
  have hLHS_eq : (fun R : ℝ ↦ compactLebesgueCovariance R (polyaProfile R) f) =
      fun R : ℝ ↦ (∫ u in Set.Ioc (-R) R, polyaProfile R u * f u ^ 2) *
          (∫ u in Set.Ioc (-R) R, polyaProfile R u * (1 : ℝ)) -
        (∫ u in Set.Ioc (-R) R, polyaProfile R u * f u) *
          (∫ u in Set.Ioc (-R) R, polyaProfile R u * f u) := by
    funext R
    simp only [compactLebesgueCovariance, mul_one, pow_two]
  have hRHS_eq : (∫ w, polyaDensity w * f w ^ 2) * (∫ w, polyaDensity w * (1 : ℝ)) -
      (∫ w, polyaDensity w * f w) * (∫ w, polyaDensity w * f w) = variance f polyaMeasure := by
    rw [← hgen (fun w => f w ^ 2), ← hgen f]
    simp only [mul_one]
    rw [integral_polyaDensity, ProbabilityTheory.variance_eq_sub (window_memLp_polyaMeasure hf)]
    simp only [Pi.pow_apply]
    ring
  rw [hLHS_eq, ← hRHS_eq]
  exact hmoments

/-- The octant copy moment over sixteen is four times the canonical Hecke
packet sum of the coherent coefficient. -/
theorem copyMoment_sixteenth_eq_four_packetSum {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (c : ℕ → ℝ) :
    (1 / 16 : ℝ) * octantCopyMoment S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p c) (fun _ ↦ 1) =
      4 * ∑ i, RHClose.CanonicalHeckePacketTrace.canonicalPacketContribution S M
        (Finset.Ico 1 p) (coherentHorizonCoefficient p c) i := by
  rw [octantCopyMoment_coherent_eq,
    RHClose.CanonicalHeckePacketTrace.coherentHorizonTraceSquare_eq_sum_canonicalPacketContribution
      S M c]
  ring

/-- The arithmetic match of the octant copy moment with the finite horizon pair
covariance of the canonical profile, uniformly in large taper widths. -/
def CanonicalCovarianceMatch
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (coefficient : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ k in atTop,
    |(1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (coefficient k))
        (fun _ ↦ 1) -
      compactHorizonPairCovariance R (G.levelPrime (rung k)) (polyaProfile R) f| ≤ ε

/-- **The variance approximation from the canonical-profile match.** -/
theorem varianceCovarianceApprox_of_canonicalMatch
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (coefficient : ℕ → ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hmatch : CanonicalCovarianceMatch G rung coefficient f) :
    VarianceCovarianceApprox G rung coefficient f := by
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hmatch ε hε
  have htendsto := compactLebesgueCovariance_polyaProfile_tendsto hx hf
  have hev : ∀ᶠ R : ℝ in atTop,
      |compactLebesgueCovariance R (polyaProfile R) f - variance f polyaMeasure| ≤ ε := by
    have h := (Metric.tendsto_nhds.mp htendsto) ε hε
    filter_upwards [h] with R hR
    rw [Real.dist_eq] at hR
    exact hR.le
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp hev
  set R : ℝ := max (max R₀ R₁) 0 with hRdef
  have hR0R : R₀ ≤ R := le_trans (le_max_left R₀ R₁) (le_max_left (max R₀ R₁) 0)
  have hR1R : R₁ ≤ R := le_trans (le_max_right R₀ R₁) (le_max_left (max R₀ R₁) 0)
  obtain ⟨hp0, hp1, hp2⟩ := polyaProfile_compact hf R
  exact ⟨R, polyaProfile R, le_max_right (max R₀ R₁) 0, hp0, hp1, hp2,
    hR₁ R hR1R, hR₀ R hR0R⟩

/-- **RH from the octant close with the canonical variance profile.** -/
theorem riemannHypothesis_of_octantCanonicalMatch
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      EnergyPackingApprox G rung metric (window x f) f)
    (hmatch : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      CanonicalCovarianceMatch G rung (window x f) f) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_octantHorizonApprox G rung metric window e0 e1 chi0 chi1
    hlevels henergy
    (fun x hx f hf ↦ varianceCovarianceApprox_of_canonicalMatch G rung
      (window x f) hx hf (hmatch x hx f hf))

#print axioms polyaProfile_compact
#print axioms compactLebesgueCovariance_polyaProfile_tendsto
#print axioms copyMoment_sixteenth_eq_four_packetSum
#print axioms varianceCovarianceApprox_of_canonicalMatch
#print axioms riemannHypothesis_of_octantCanonicalMatch

end

end RHClose.OctantVarianceProfile
