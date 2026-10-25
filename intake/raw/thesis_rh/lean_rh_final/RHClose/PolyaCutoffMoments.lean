import RHClose.PolyaMixedCutoff

/-!
# Pole moments and compact factors for the Pólya cutoff

This file records three elementary limit facts needed after the mixed Pólya
remainder has been removed:

* the exact pole moment of the actual Pólya kernel;
* convergence of the pole moments of the explicit compact cutoffs;
* eventual exactness of those cutoffs on any fixed compactly supported factor.

Searches for `poleMoment Phi`, `Mellin root at zero`, `compact support eventual
cutoff`, `support bounded`, and `tsupport closed ball` across `SpherePacking/`,
vendored Mathlib, `ClassicalRH/`, `PrimeNumberTheoremAnd/`,
`RiemannHypothesis/`, and `RHClose/` found no existing theorem with these
conclusions.  The proof reduces to `PolyaTransform.polyaTransform_holds`,
`Xi.xi_zero`, `PolyaKernelSchwartz.polyaMellinIntegrable_holds`, the explicit
taper API, and Mathlib's dominated convergence and compact-set boundedness.

No RH hypothesis or positivity of the Weil form is used.
-/

namespace RHClose.PolyaCutoffMoments

open MeasureTheory Filter
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.PolyaKernel RiemannHypothesis.Xi
open RHClose.PolyaMixedCutoff

/-- The pole moment of the actual Pólya kernel is exactly `1/4`. -/
theorem poleMoment_Phi : poleMoment Phi = 1 / 4 := by
  have hcast : mellinWindow Phi 0 = (poleMoment Phi : ℂ) := by
    unfold mellinWindow poleMoment
    rw [← integral_complex_ofReal]
    congr 1
    funext w
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
  have htransform := polyaTransform_holds (0 : ℂ)
  rw [hcast, xi_zero] at htransform
  apply Complex.ofReal_injective
  norm_num at htransform ⊢
  exact htransform

private noncomputable def poleEnvelope (w : ℝ) : ℝ :=
  |Phi w| * Real.exp (-w / 2)

private theorem poleEnvelope_integrable : Integrable poleEnvelope := by
  refine (polyaMellinIntegrable_holds (0 : ℂ)).norm.congr ?_
  filter_upwards with w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  dsimp [poleEnvelope]
  congr 2
  simp
  ring

private theorem cutoff_pole_integrand_bound (n : ℕ) (w : ℝ) :
    ‖cutoffPhi n w * Real.exp (-w / 2)‖ ≤ poleEnvelope w := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc0 : 0 ≤ cutoff n w := taper_nonneg _ _
  have hc1 : cutoff n w ≤ 1 := taper_le_one _ _
  have hcut : |cutoffPhi n w| ≤ |Phi w| := by
    rw [cutoffPhi, abs_mul, abs_of_nonneg hc0]
    simpa using mul_le_mul_of_nonneg_left hc1 (abs_nonneg (Phi w))
  exact mul_le_mul_of_nonneg_right hcut (Real.exp_pos _).le

/-- The pole moments of the compact Pólya cutoffs converge to the exact value
`1/4`. -/
theorem poleMoment_cutoffPhi_tendsto :
    Tendsto (fun n => poleMoment (cutoffPhi n)) atTop (nhds (1 / 4 : ℝ)) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n w => cutoffPhi n w * Real.exp (-w / 2))
    (f := fun w => Phi w * Real.exp (-w / 2))
    poleEnvelope (fun n => ?_) poleEnvelope_integrable
    (fun n => Filter.Eventually.of_forall (cutoff_pole_integrand_bound n)) ?_
  · change Tendsto (fun n => poleMoment (cutoffPhi n)) atTop
      (nhds (poleMoment Phi)) at h
    simpa only [poleMoment_Phi] using h
  · have hc : Continuous (fun w => cutoffPhi n w * Real.exp (-w / 2)) := by
      have := polya_smooth.continuous
      have := (taper_contDiff (2 * (n : ℝ) + 2 * taperδ)
        (n := (⊤ : ℕ∞))).continuous
      unfold cutoffPhi cutoff
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards with w
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_one w] with n hn
    simp [cutoffPhi, hn]

/-- Every fixed compactly supported function is eventually unchanged by the
flat core of the expanding cutoff. -/
theorem eventually_cutoff_mul_eq_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : HasCompactSupport f) :
    ∀ᶠ n : ℕ in atTop, (fun w => cutoff n w * f w) = f := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop N] with n hn
  funext w
  by_cases hw : f w = 0
  · simp [hw]
  · have hwmem : w ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hw)
    have hwR := hR hwmem
    have habsR : |w| ≤ R := by simpa [Real.dist_eq] using hwR
    have hRN : R ≤ (N : ℝ) := hN
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hcore : cutoff n w = 1 := by
      apply taper_eq_one
      dsimp [cutoff]
      linarith
    simp [hcore]

/-- Multiplying a fixed compactly supported factor by the cutoff Pólya kernel
eventually agrees pointwise with multiplying it by the full Pólya kernel. -/
theorem eventually_cutoffPhi_mul_eq_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : HasCompactSupport f) :
    ∀ᶠ n : ℕ in atTop,
      (fun w => cutoffPhi n w * f w) = fun w => Phi w * f w := by
  filter_upwards [eventually_cutoff_mul_eq_of_hasCompactSupport hf] with n hn
  funext w
  have hw := congrFun hn w
  simp only [cutoffPhi]
  calc
    Phi w * cutoff n w * f w = Phi w * (cutoff n w * f w) := by ring
    _ = Phi w * f w := by rw [hw]

/-- The same eventual exactness holds for the squared companion factor used
in the weighted identity. -/
theorem eventually_cutoffPhi_mul_sq_eq_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : HasCompactSupport f) :
    ∀ᶠ n : ℕ in atTop,
      (fun w => cutoffPhi n w * f w ^ 2) = fun w => Phi w * f w ^ 2 := by
  filter_upwards [eventually_cutoff_mul_eq_of_hasCompactSupport hf] with n hn
  funext w
  have hw := congrFun hn w
  simp only [cutoffPhi]
  calc
    Phi w * cutoff n w * f w ^ 2 = Phi w * (cutoff n w * f w) * f w := by ring
    _ = Phi w * f w ^ 2 := by rw [hw]; ring

#print axioms RHClose.PolyaCutoffMoments.poleMoment_Phi
#print axioms RHClose.PolyaCutoffMoments.poleMoment_cutoffPhi_tendsto
#print axioms RHClose.PolyaCutoffMoments.eventually_cutoff_mul_eq_of_hasCompactSupport
#print axioms RHClose.PolyaCutoffMoments.eventually_cutoffPhi_mul_eq_of_hasCompactSupport
#print axioms RHClose.PolyaCutoffMoments.eventually_cutoffPhi_mul_sq_eq_of_hasCompactSupport

end RHClose.PolyaCutoffMoments
