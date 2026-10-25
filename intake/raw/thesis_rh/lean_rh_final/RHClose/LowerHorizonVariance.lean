import RHClose.PolyaProbability
import RHClose.GoldenHorizonCovarianceQuadrature
import RiemannHypothesis.TaperWindow

/-!
# Even-window variance from the lower horizon alone

The Pólya density and admissible windows are even.  Their full-line
three-moment covariance is therefore four times the positive-half-line
covariance.  This removes a *geometric* need for shells above the moving
level `P` in the variance channel, provided the lower-shell quadrature is
proved with the corresponding factor.  It does not construct the Brandt
window lift or establish the RH-strength energy comparison.
-/

namespace RHClose.LowerHorizonVariance

open MeasureTheory ProbabilityTheory Filter
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.PolyaProbability
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonVarianceQuadrature
open RHClose.GoldenHorizonCovarianceQuadrature
open scoped Topology BigOperators

noncomputable section

/-- Reflection of an integrable even function turns its full-line integral
into twice the strictly positive half-line integral. -/
theorem integral_even_eq_two_positive (g : ℝ → ℝ)
    (hg : ∀ u, g (-u) = g u) (hgi : Integrable g) :
    (∫ u : ℝ, g u) = 2 * ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hsplit : (∫ u : ℝ, g u) =
      (∫ u in Set.Iic (0 : ℝ), g u) +
        ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [← MeasureTheory.setIntegral_univ (f := g),
      ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact MeasureTheory.setIntegral_union
      (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hgi.integrableOn hgi.integrableOn
  have hreflect : (∫ u in Set.Iic (0 : ℝ), g u) =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
    have h := integral_comp_neg_Ioi (0 : ℝ) g
    rw [neg_zero] at h
    rw [← h]
    congr 1
    funext u
    exact hg u
  rw [hsplit, hreflect]
  ring

/-- Full-line covariance of even data is four times its positive-half-line
counterpart.  No normalization or positivity premise is needed. -/
theorem even_covariance_eq_four_positive
    (rho f : ℝ → ℝ)
    (h0even : ∀ u, rho (-u) = rho u)
    (hfeven : ∀ u, f (-u) = f u)
    (h0 : Integrable rho)
    (h1 : Integrable (fun u => rho u * f u))
    (h2 : Integrable (fun u => rho u * f u ^ 2)) :
    (∫ u : ℝ, rho u * f u ^ 2) * (∫ u : ℝ, rho u) -
      (∫ u : ℝ, rho u * f u) ^ 2 =
      4 * ((∫ u in Set.Ioi (0 : ℝ), rho u * f u ^ 2) *
        (∫ u in Set.Ioi (0 : ℝ), rho u) -
        (∫ u in Set.Ioi (0 : ℝ), rho u * f u) ^ 2) := by
  have hm0 := integral_even_eq_two_positive rho h0even h0
  have hm1 := integral_even_eq_two_positive (fun u => rho u * f u)
    (fun u => by change rho (-u) * f (-u) = rho u * f u
                 rw [h0even, hfeven]) h1
  have hm2 := integral_even_eq_two_positive (fun u => rho u * f u ^ 2)
    (fun u => by change rho (-u) * f (-u) ^ 2 = rho u * f u ^ 2
                 rw [h0even, hfeven]) h2
  rw [hm0, hm1, hm2]
  ring

theorem polyaDensity_even (u : ℝ) : polyaDensity (-u) = polyaDensity u := by
  unfold polyaDensity
  rw [show -u / 2 = -(u / 2) by ring, Real.cosh_neg, polya_even]

/-- The global variance in the exact Pólya/Weil criterion is four times
the lower-half covariance for every admissible even window. -/
theorem polyaVariance_eq_four_positive
    {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    variance f polyaMeasure =
      4 * ((∫ u in Set.Ioi (0 : ℝ), polyaDensity u * f u ^ 2) *
        (∫ u in Set.Ioi (0 : ℝ), polyaDensity u) -
        (∫ u in Set.Ioi (0 : ℝ), polyaDensity u * f u) ^ 2) := by
  have hfsq : IsWindow x (fun u => f u ^ 2) := by
    refine ⟨hf.smooth.pow 2, ?_, ?_⟩
    · intro u
      rw [hf.even]
    · intro u hu
      rw [hf.support u hu]
      norm_num
  have h1 : Integrable (fun u => polyaDensity u * f u) :=
    (polyaDensity_continuous.mul hf.smooth.continuous).integrable_of_hasCompactSupport
      ((RiemannHypothesis.WindowL2.window_hasCompactSupport hf).mul_left)
  have h2 : Integrable (fun u => polyaDensity u * f u ^ 2) :=
    (polyaDensity_continuous.mul (hf.smooth.continuous.pow 2)).integrable_of_hasCompactSupport
      ((RiemannHypothesis.WindowL2.window_hasCompactSupport hfsq).mul_left)
  have hmeasure (g : ℝ → ℝ) :
      (∫ u, g u ∂polyaMeasure) = ∫ u, polyaDensity u * g u := by
    rw [polyaMeasure, integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_ofReal (polyaDensity_nonneg _), smul_eq_mul]
    · exact ENNReal.measurable_ofReal.comp polyaDensity_continuous.measurable
    · exact Eventually.of_forall fun u => ENNReal.ofReal_lt_top
  calc
    variance f polyaMeasure =
        (∫ u, polyaDensity u * f u ^ 2) *
          (∫ u, polyaDensity u) -
          (∫ u, polyaDensity u * f u) ^ 2 := by
      rw [variance_eq_sub (window_memLp_polyaMeasure hf)]
      simp only [Pi.pow_apply]
      rw [hmeasure (fun u => f u ^ 2), hmeasure f,
        integral_polyaDensity]
      ring
    _ = _ := even_covariance_eq_four_positive polyaDensity f
      polyaDensity_even hf.even polyaDensity_integrable h1 h2

/-- The positive-half-line covariance appearing in the corrected
orientation normalization. -/
def positivePolyaCovariance (f : ℝ → ℝ) : ℝ :=
  (∫ u in Set.Ioi (0 : ℝ), polyaDensity u * f u ^ 2) *
    (∫ u in Set.Ioi (0 : ℝ), polyaDensity u) -
    (∫ u in Set.Ioi (0 : ℝ), polyaDensity u * f u) ^ 2

theorem four_positivePolyaCovariance_eq_variance
    {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    4 * positivePolyaCovariance f = variance f polyaMeasure := by
  simpa only [positivePolyaCovariance] using
    (polyaVariance_eq_four_positive hf).symm

/-! ## Cofinal lower-shell covariance for smooth one-sided profiles -/

/-- The literal lower half of the compact moving horizon shell. -/
def compactLowerHorizonShells (R : ℝ) (P : ℕ) : Finset ℕ :=
  (compactHorizonShells R P).filter (fun n => n < P)

/-- The lower-shell pair covariance, assembled before the cofinal limit. -/
def compactLowerHorizonPairCovariance (R : ℝ) (P : ℕ)
    (rho f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ n ∈ compactLowerHorizonShells R P,
      ∑ m ∈ compactLowerHorizonShells R P,
        compactHorizonMass P n rho * compactHorizonMass P m rho *
          (f (horizonDistance P n) - f (horizonDistance P m)) ^ 2

theorem compactLowerHorizonPairCovariance_eq_moments
    (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ) :
    compactLowerHorizonPairCovariance R P rho f =
      compactLowerHorizonLebesgueSum R P (fun u => rho u * f u ^ 2) *
        compactLowerHorizonLebesgueSum R P rho -
        compactLowerHorizonLebesgueSum R P (fun u => rho u * f u) ^ 2 := by
  unfold compactLowerHorizonPairCovariance
  rw [half_weightedPairSq_eq_moments]
  unfold compactLowerHorizonLebesgueSum compactLowerHorizonShells
    compactHorizonShells compactHorizonMass horizonLebesgueTerm
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring

/-- The lower-shell covariance has its compact continuum limit along any
cofinal level sequence, when the three moment profiles are smooth and vanish
on the nonpositive half-line.  A smooth one-sided taper supplies these
premises for the Pólya density. -/
theorem compactLowerHorizonPairCovariance_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (rho f : ℝ → ℝ)
    (h0 : CompactHorizonProfile R rho)
    (h1 : CompactHorizonProfile R (fun u => rho u * f u))
    (h2 : CompactHorizonProfile R (fun u => rho u * f u ^ 2))
    (hz0 : ∀ u, u ≤ 0 → rho u = 0) :
    Tendsto (fun i => compactLowerHorizonPairCovariance R (P i) rho f) l
      (nhds (compactLebesgueCovariance R rho f)) := by
  have hz1 : ∀ u, u ≤ 0 → rho u * f u = 0 := by
    intro u hu
    rw [hz0 u hu, zero_mul]
  have hz2 : ∀ u, u ≤ 0 → rho u * f u ^ 2 = 0 := by
    intro u hu
    rw [hz0 u hu, zero_mul]
  have ht0 := compactLowerHorizonLebesgueSum_tendsto_of_natCofinal
    hlevels hR rho hz0 h0.contDiff h0.support h0.left_zero h0.right_zero
  have ht1 := compactLowerHorizonLebesgueSum_tendsto_of_natCofinal
    hlevels hR (fun u => rho u * f u) hz1
    h1.contDiff h1.support h1.left_zero h1.right_zero
  have ht2 := compactLowerHorizonLebesgueSum_tendsto_of_natCofinal
    hlevels hR (fun u => rho u * f u ^ 2) hz2
    h2.contDiff h2.support h2.left_zero h2.right_zero
  have hlim := (ht2.mul ht0).sub (ht1.mul ht1)
  simpa only [compactLowerHorizonPairCovariance_eq_moments,
    compactLebesgueCovariance, pow_two] using hlim

/-! ## The actual one-sided Pólya profile at fixed cutoffs -/

/-- A smooth positive-half taper: it vanishes at and below zero and is one
above the transition width `epsilon`. -/
def positiveTransition (epsilon u : ℝ) : ℝ :=
  Real.smoothTransition (u / epsilon)

/-- Compact Pólya density on the lower-horizon side, with a removable
transition at `u=0` to satisfy the existing `C¹` moving-prime theorem. -/
def lowerPolyaProfile (R epsilon u : ℝ) : ℝ :=
  RiemannHypothesis.taper (2 * R) u *
    positiveTransition epsilon u * polyaDensity u

theorem lowerPolyaProfile_nonpositive_zero {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (R : ℝ) {u : ℝ} (hu : u ≤ 0) :
    lowerPolyaProfile R epsilon u = 0 := by
  have hdiv : u / epsilon ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hepsilon.le
  unfold lowerPolyaProfile positiveTransition
  rw [Real.smoothTransition.zero_of_nonpos hdiv]
  ring

private theorem polyaDensity_contDiff : ContDiff ℝ (⊤ : ℕ∞) polyaDensity := by
  unfold polyaDensity
  exact (contDiff_const.mul
    (Real.contDiff_cosh.comp (contDiff_id.div_const 2))).mul polya_smooth

private theorem taper_two_mul_endpoints_zero (R : ℝ) :
    RiemannHypothesis.taper (2 * R) R = 0 ∧
      RiemannHypothesis.taper (2 * R) (-R) = 0 := by
  constructor
  · unfold RiemannHypothesis.taper RiemannHypothesis.taperFactor1
      RiemannHypothesis.taperFactor2
    have h0 : (2 * R / 2 - R) / RiemannHypothesis.taperδ = 0 := by ring
    rw [h0, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul]
  · unfold RiemannHypothesis.taper RiemannHypothesis.taperFactor1
      RiemannHypothesis.taperFactor2
    have h0 : (2 * R / 2 + -R) / RiemannHypothesis.taperδ = 0 := by ring
    rw [h0, Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero]

/-- The three smoothness and endpoint conditions for the moving-prime
quadrature, uniformly for a fixed cutoff and an arbitrary smooth factor. -/
theorem lowerPolyaProfile_compact (R epsilon : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    CompactHorizonProfile R
      (fun u => lowerPolyaProfile R epsilon u * g u) := by
  have htransition : ContDiff ℝ (⊤ : ℕ∞) (positiveTransition epsilon) := by
    unfold positiveTransition
    exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const epsilon)
  have hprofile : ContDiff ℝ (⊤ : ℕ∞)
      (fun u => lowerPolyaProfile R epsilon u * g u) := by
    unfold lowerPolyaProfile
    exact (((RiemannHypothesis.taper_contDiff (2 * R)).mul htransition).mul
      polyaDensity_contDiff).mul hg
  have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Real.exp (u / 2)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const 2)
  obtain ⟨htR, htmR⟩ := taper_two_mul_endpoints_zero R
  refine ⟨(hExp.mul hprofile).of_le (by exact_mod_cast le_top), ?_, ?_, ?_⟩
  · intro u hu
    by_contra hmem
    have hgt : R < |u| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with hu | hu
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs u)
      · exact lt_of_lt_of_le hu (le_abs_self u)
    have ht : RiemannHypothesis.taper (2 * R) u = 0 :=
      RiemannHypothesis.taper_support (2 * R) u
        (by rwa [show 2 * R / 2 = R by ring])
    have hz : horizonLebesgueProfile
        (fun v => lowerPolyaProfile R epsilon v * g v) u = 0 := by
      unfold horizonLebesgueProfile lowerPolyaProfile
      simp [ht]
    exact hu hz
  · unfold horizonLebesgueProfile lowerPolyaProfile
    simp [htmR]
  · unfold horizonLebesgueProfile lowerPolyaProfile
    simp [htR]

/-- For every admissible window, a single fixed lower-horizon profile
produces the compact covariance limit along any cofinal prime-level
sequence.  Sending the two smooth cutoffs to their limits remains separate. -/
theorem lowerPolyaProfile_covariance_tendsto
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {x R epsilon : ℝ} (hR : 0 ≤ R) (hepsilon : 0 < epsilon)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun i => compactLowerHorizonPairCovariance R (P i)
        (lowerPolyaProfile R epsilon) f) l
      (nhds (compactLebesgueCovariance R
        (lowerPolyaProfile R epsilon) f)) := by
  have h0 := lowerPolyaProfile_compact R epsilon
    (g := fun _ => (1 : ℝ)) contDiff_const
  have h1 := lowerPolyaProfile_compact R epsilon hf.smooth
  have h2 := lowerPolyaProfile_compact R epsilon (hf.smooth.pow 2)
  apply compactLowerHorizonPairCovariance_tendsto_of_natCofinal
    hlevels hR (lowerPolyaProfile R epsilon) f
  · simpa only [mul_one] using h0
  · exact h1
  · exact h2
  · intro u hu
    exact lowerPolyaProfile_nonpositive_zero hepsilon R hu

end

end RHClose.LowerHorizonVariance

#print axioms RHClose.LowerHorizonVariance.integral_even_eq_two_positive
#print axioms RHClose.LowerHorizonVariance.even_covariance_eq_four_positive
#print axioms RHClose.LowerHorizonVariance.polyaVariance_eq_four_positive
#print axioms RHClose.LowerHorizonVariance.four_positivePolyaCovariance_eq_variance
#print axioms RHClose.LowerHorizonVariance.compactLowerHorizonPairCovariance_eq_moments
#print axioms RHClose.LowerHorizonVariance.compactLowerHorizonPairCovariance_tendsto_of_natCofinal
#print axioms RHClose.LowerHorizonVariance.lowerPolyaProfile_covariance_tendsto
