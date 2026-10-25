import RHClose.PolyaMovingPrime

/-!
# The normalized compact moving prime rate

This draft connects the moving Abel sum to the actual coefficient
`Lambda(n) / sqrt(n)` and the Pólya normalization `4*cosh(w/2)`.  It remains
finite at every base point.  No infinite prime sum or spectral estimate is
asserted here.
-/

namespace RHClose.PolyaMovingRate

open Filter Set
open scoped ArithmeticFunction BigOperators Topology
open RHClose.PolyaMovingPrime

/-- The actual two-translate prime rate over the moving compact support
interval. -/
noncomputable def movingPrimeRate (R : ℝ) (F : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊Real.exp (w - R)⌋₊ ⌊Real.exp (w + R)⌋₊,
    (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
      (F (w - Real.log (n : ℝ)) + F (w + Real.log (n : ℝ))) /
        (4 * Real.cosh (w / 2))

private theorem exp_neg_log_div_two {x : ℝ} (hx : 0 < x) :
    Real.exp (-Real.log x / 2) = 1 / Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx,
    eq_div_iff (Real.exp_ne_zero _), ← Real.exp_add]
  ring_nf
  simp

/-- Once the base point lies beyond the profile radius, every forward
translate indexed by a positive integer vanishes. -/
theorem profile_add_log_eq_zero {R w : ℝ} {F : ℝ → ℝ}
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R) (hw : R < w)
    {n : ℕ} (hn : 1 ≤ n) :
    F (w + Real.log (n : ℝ)) = 0 := by
  by_contra hne
  have hmem := hFsupp hne
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hn
  exact (not_le_of_gt (by linarith : R < w + Real.log (n : ℝ))) hmem.2

/-- Beyond the profile radius, the two-translate rate is the one-sided Abel
sum divided by its residual hyperbolic normalization. -/
theorem movingPrimeRate_eq_movingPrimeSum {R w : ℝ} {F : ℝ → ℝ}
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R) (hw : R < w) :
    movingPrimeRate R F w =
      movingPrimeSum R F w / (2 * (1 + Real.exp (-w))) := by
  let s : Finset ℕ :=
    Finset.Ioc ⌊Real.exp (w - R)⌋₊ ⌊Real.exp (w + R)⌋₊
  have hsum :
      (∑ n ∈ s,
        (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
          (F (w - Real.log (n : ℝ)) + F (w + Real.log (n : ℝ)))) =
      ∑ n ∈ s,
        RHClose.PolyaMovingWeight.movingWeight w F (n : ℝ) *
          ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_congr rfl
    intro n hnmem
    have hnpos : 0 < n :=
      lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hnmem).1
    have hnone : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hnpos.ne'
    have hnposR : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [profile_add_log_eq_zero hFsupp hw hnone, add_zero,
      RHClose.PolyaMovingWeight.movingWeight_of_pos w F hnposR,
      exp_neg_log_div_two hnposR]
    ring
  have hrel : Real.exp (-(w / 2)) =
      Real.exp (w / 2) * Real.exp (-w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : 4 * Real.cosh (w / 2) =
      2 * Real.exp (w / 2) * (1 + Real.exp (-w)) := by
    rw [Real.cosh_eq, hrel]
    ring
  have hinv : Real.exp (-w / 2) = (Real.exp (w / 2))⁻¹ := by
    rw [show -w / 2 = -(w / 2) by ring, Real.exp_neg]
  unfold movingPrimeRate movingPrimeSum
  rw [← Finset.sum_div, hsum, hden, hinv]
  field_simp [Real.exp_ne_zero]
  ring

/-- For one fixed compact profile, the normalized actual finite prime rate
tends to half of its compact pole moment. -/
theorem movingPrimeRate_tendsto {R : ℝ} (hR : 0 ≤ R)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R)
    (hFlo : F (-R) = 0) (hFhi : F R = 0) :
    Tendsto (movingPrimeRate R F) atTop
      (𝓝 (compactPoleMoment R F / 2)) := by
  have hsum := movingPrimeSum_tendsto hR hF hFsupp hFlo hFhi
  have hexp : Tendsto (fun w : ℝ => Real.exp (-w)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hden : Tendsto (fun w : ℝ => 2 * (1 + Real.exp (-w))) atTop (𝓝 2) := by
    convert tendsto_const_nhds.mul (tendsto_const_nhds.add hexp) using 1
    norm_num
  have hquot := hsum.div hden (by norm_num : (2 : ℝ) ≠ 0)
  apply hquot.congr'
  filter_upwards [eventually_gt_atTop R] with w hw
  exact (movingPrimeRate_eq_movingPrimeSum hFsupp hw).symm

#print axioms movingPrimeRate
#print axioms profile_add_log_eq_zero
#print axioms movingPrimeRate_eq_movingPrimeSum
#print axioms movingPrimeRate_tendsto

end RHClose.PolyaMovingRate
