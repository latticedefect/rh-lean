import RHClose.PolyaMixedCutoff
import RHClose.WeightedJumpIdentity
import RHClose.PhiPositivity

/-!
# Pólya weighted-jump cutoff limit

For a continuous compactly supported multiplier `f`, the translated square
difference has compact support.  This makes the full Pólya weighted jump
integrable without asking for a separate global product estimate.  The explicit
cutoffs are bounded by one and eventually equal one at every fixed point, so
dominated convergence gives the cutoff limit at each fixed translation.

The cutoff family is also pointwise increasing: both affine arguments of
`Real.smoothTransition` increase with the natural-number cutoff index.  Global
nonnegativity of `Phi` then makes the cutoff weighted jumps nonnegative and
monotone.

Corpus search before implementation: `weighted jump`, `Dirichlet form`,
`ground-state transform`, `compact support shift`, `dominated convergence`, and
`smoothTransition.monotone` were searched in the vendored `SpherePacking/` and
Mathlib trees and in `ClassicalRH/`, `PrimeNumberTheoremAnd/`,
`RiemannHypothesis/`, and `RHClose/`.  The proof stands on
`RHClose/PolyaMixedCutoff.lean` (`cutoffPhi`, `cutoff_eventually_one`),
`RHClose/WeightedJumpIdentity.lean` (`weightedJump`),
`RHClose/PhiPositivity.lean` (`phiNonneg_holds`), Mathlib's
`Real.smoothTransition.monotone`, compact-support algebra, and
`MeasureTheory.tendsto_integral_of_dominated_convergence`.

Verification: the direct cached selected-file check passed with two Lean threads
and the authorized 6144 MiB cap, writing explicit `.olean` and `.ilean`
artifacts.  All seven public declarations report only `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorry`, added axiom, or
`native_decide`.  Independent guarded MCP review remains with the root task.
-/

namespace RHClose.PolyaWeightedJumpLimit

open MeasureTheory Filter
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.PolyaMixedCutoff RHClose.WeightedJumpIdentity

private theorem shifted_difference_hasCompactSupport {f : ℝ → ℝ}
    (hf : HasCompactSupport f) (u : ℝ) :
    HasCompactSupport (fun w => f w - f (w + u)) := by
  have hshift : HasCompactSupport (fun w => f (w + u)) := by
    simpa [Function.comp_def] using
      hf.comp_homeomorph (Homeomorph.addRight u)
  simpa [sub_eq_add_neg] using hf.add hshift.neg

private theorem shifted_difference_sq_hasCompactSupport {f : ℝ → ℝ}
    (hf : HasCompactSupport f) (u : ℝ) :
    HasCompactSupport (fun w => (f w - f (w + u)) ^ 2) := by
  have hdiff := shifted_difference_hasCompactSupport hf u
  simpa [pow_two] using hdiff.mul_right (f' := fun w => f w - f (w + u))

/-- The full Pólya weighted-jump integrand is integrable whenever the multiplier
is continuous and compactly supported. -/
theorem weightedJump_integrable {f : ℝ → ℝ} (hfc : Continuous f)
    (hf : HasCompactSupport f) (u : ℝ) :
    Integrable
      (fun w => Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2) := by
  have hcont : Continuous
      (fun w => Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2) := by
    have hPhi := polya_smooth.continuous
    fun_prop
  exact hcont.integrable_of_hasCompactSupport
    (shifted_difference_sq_hasCompactSupport hf u).mul_left

private theorem cutoff_weightedJump_integrable {f : ℝ → ℝ}
    (hfc : Continuous f) (hf : HasCompactSupport f) (n : ℕ) (u : ℝ) :
    Integrable
      (fun w => cutoffPhi n w * cutoffPhi n (w + u) *
        (f w - f (w + u)) ^ 2) := by
  have hcut : Continuous (cutoffPhi n) := (cutoffPhi_isWindow n).smooth.continuous
  have hcont : Continuous
      (fun w => cutoffPhi n w * cutoffPhi n (w + u) *
        (f w - f (w + u)) ^ 2) := by
    fun_prop
  exact hcont.integrable_of_hasCompactSupport
    (shifted_difference_sq_hasCompactSupport hf u).mul_left

/-- The explicit cutoff increases with its natural-number index. -/
theorem cutoff_mono {m n : ℕ} (hmn : m ≤ n) (w : ℝ) :
    cutoff m w ≤ cutoff n w := by
  have hcast : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hδ : 0 < taperδ := taperδ_pos
  have h1 :
      (2 * (m : ℝ) + 2 * taperδ) / 2 - w ≤
        (2 * (n : ℝ) + 2 * taperδ) / 2 - w := by linarith
  have h2 :
      (2 * (m : ℝ) + 2 * taperδ) / 2 + w ≤
        (2 * (n : ℝ) + 2 * taperδ) / 2 + w := by linarith
  unfold cutoff taper taperFactor1 taperFactor2
  apply mul_le_mul
  · exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right h1 hδ.le)
  · exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right h2 hδ.le)
  · exact Real.smoothTransition.nonneg _
  · exact Real.smoothTransition.nonneg _

/-- Every Pólya cutoff is pointwise nonnegative. -/
theorem cutoffPhi_nonneg (n : ℕ) (w : ℝ) : 0 ≤ cutoffPhi n w := by
  exact mul_nonneg (RHClose.PhiPositivity.phiNonneg_holds w)
    (taper_nonneg _ _)

/-- The Pólya cutoff family is pointwise increasing. -/
theorem cutoffPhi_mono {m n : ℕ} (hmn : m ≤ n) (w : ℝ) :
    cutoffPhi m w ≤ cutoffPhi n w := by
  unfold cutoffPhi
  exact mul_le_mul_of_nonneg_left (cutoff_mono hmn w)
    (RHClose.PhiPositivity.phiNonneg_holds w)

/-- Every cutoff weighted jump is nonnegative. -/
theorem weightedJump_cutoff_nonneg (n : ℕ) (f : ℝ → ℝ) (u : ℝ) :
    0 ≤ weightedJump (cutoffPhi n) f u := by
  unfold weightedJump
  apply integral_nonneg
  intro w
  exact mul_nonneg
    (mul_nonneg (cutoffPhi_nonneg n w) (cutoffPhi_nonneg n (w + u)))
    (sq_nonneg _)

/-- For a continuous compactly supported multiplier and fixed translation, the
cutoff weighted jump is monotone in the cutoff index. -/
theorem weightedJump_cutoff_monotone {f : ℝ → ℝ} (hfc : Continuous f)
    (hf : HasCompactSupport f) (u : ℝ) :
    Monotone (fun n => weightedJump (cutoffPhi n) f u) := by
  intro m n hmn
  unfold weightedJump
  apply integral_mono
  · exact cutoff_weightedJump_integrable hfc hf m u
  · exact cutoff_weightedJump_integrable hfc hf n u
  · intro w
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul (cutoffPhi_mono hmn w) (cutoffPhi_mono hmn (w + u))
      (cutoffPhi_nonneg m (w + u)) (cutoffPhi_nonneg n w)

/-- For a continuous compactly supported multiplier and fixed translation, the
explicit cutoff weighted jump converges to the full Pólya weighted jump. -/
theorem weightedJump_cutoff_tendsto {f : ℝ → ℝ} (hfc : Continuous f)
    (hf : HasCompactSupport f) (u : ℝ) :
    Tendsto (fun n => weightedJump (cutoffPhi n) f u) atTop
      (nhds (weightedJump Phi f u)) := by
  have hlimit := weightedJump_integrable hfc hf u
  have hDCT := tendsto_integral_of_dominated_convergence
    (F := fun n w => cutoffPhi n w * cutoffPhi n (w + u) *
      (f w - f (w + u)) ^ 2)
    (f := fun w => Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2)
    (fun w => ‖Phi w * Phi (w + u) * (f w - f (w + u)) ^ 2‖)
    (fun n => (cutoff_weightedJump_integrable hfc hf n u).aestronglyMeasurable)
    hlimit.norm (fun n => Filter.Eventually.of_forall fun w => ?_) ?_
  · simpa only [weightedJump] using hDCT
  · have hc0 : 0 ≤ cutoff n w := taper_nonneg _ _
    have hcu0 : 0 ≤ cutoff n (w + u) := taper_nonneg _ _
    have hc1 : cutoff n w ≤ 1 := taper_le_one _ _
    have hcu1 : cutoff n (w + u) ≤ 1 := taper_le_one _ _
    simp only [cutoffPhi, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg hc0, abs_of_nonneg hcu0]
    gcongr
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hc1 (abs_nonneg (Phi w))
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hcu1 (abs_nonneg (Phi (w + u)))
  · filter_upwards with w
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_one w, cutoff_eventually_one (w + u)]
      with n hn hnu
    simp [cutoffPhi, hn, hnu]

end RHClose.PolyaWeightedJumpLimit

#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_integrable
#print axioms RHClose.PolyaWeightedJumpLimit.cutoff_mono
#print axioms RHClose.PolyaWeightedJumpLimit.cutoffPhi_nonneg
#print axioms RHClose.PolyaWeightedJumpLimit.cutoffPhi_mono
#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_cutoff_nonneg
#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_cutoff_monotone
#print axioms RHClose.PolyaWeightedJumpLimit.weightedJump_cutoff_tendsto
