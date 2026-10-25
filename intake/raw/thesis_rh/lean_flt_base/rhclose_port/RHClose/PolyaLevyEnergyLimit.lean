import RHClose.PolyaWeightedEnergyLimit
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Identification of the full Pólya weighted Lévy energy

The finite scalar bound for the cancelled cutoff energies controls every
nonnegative exponential component.  Fatou's lemma, in the form
`MeasureTheory.integrable_of_tendsto`, first proves integrability of the full
Pólya component.  Monotone convergence then identifies its cutoff limit.
Finite-subset bounds give summability over the exponential index, after which
Tannery's theorem exchanges the cutoff limit with the full series.

Searches for `integrable_of_tendsto`, `liminf lintegral enorm`, `monotone
integral`, `summable_of_sum_le`, and `Tannery` across the vendored Mathlib,
SpherePacking, ClassicalRH, PrimeNumberTheoremAnd, RiemannHypothesis, and
RHClose corpora found the precise Mathlib reductions used below but no prior
Pólya weighted-energy identification.

No RH hypothesis, spectral gap, or assumed infinite-energy finiteness is used.
-/

namespace RHClose.PolyaLevyEnergyLimit

open MeasureTheory Filter
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RiemannHypothesis.LevyEnergy
open RiemannHypothesis.PairGramExpansion
open RHClose.PolyaMixedCutoff RHClose.PolyaWeightedJumpLimit
open RHClose.WeightedJumpIdentity RHClose.WeightedWeilIdentity
open RHClose.PolyaWeightedEnergyLimit

/-- One exponential component of the full, noncompact Pólya weighted jump
energy. -/
noncomputable def fullWeightedLevyTerm (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * weightedJump Phi f u

/-- The full Pólya weighted Lévy energy, once summability is established below. -/
noncomputable def fullWeightedLevyEnergy (f : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, fullWeightedLevyTerm f k

/-- The cutoff weighted Lévy integrand is integrable in its translation
variable.  This is the integrability statement implicit in the cancelled
quadratic-minus-bilinear identity. -/
theorem cutoff_weightedLevyIntegrand_integrableOn {x : ℝ} (_hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) (n k : ℕ) :
    IntegrableOn
      (fun u : ℝ => Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) *
        weightedJump (cutoffPhi n) f u) (Set.Ioi (0 : ℝ)) := by
  have hphi := cutoffPhi_isWindow n
  have hg := isWindow_mul_right hphi hf.smooth hf.even
  have hh := isWindow_mul_right hphi (hf.smooth.pow 2) (fun w => by rw [hf.even])
  have hb : 0 < 2 * (k : ℝ) + 1 / 2 := by positivity
  have hiG := integrableOn_levyIntegrand (one_lt_cutoffLevel n) hg hb
    (∫ w, (cutoffPhi n w * f w) ^ 2)
  have hiB := integrableOn_bilinear_levyIntegrand
    (one_lt_cutoffLevel n) hphi hh hb
    (∫ w, cutoffPhi n w * cutoffPhi n w * f w ^ 2)
  refine (hiG.sub hiB).congr ?_
  filter_upwards with u
  simp only [Pi.sub_apply]
  have h := sqSubAutocorr_sub_pairSubCrossCorr_eq_half_weightedJump
    hphi hf.smooth.continuous u
  have hmass :
      (∫ w, cutoffPhi n w * (cutoffPhi n w * f w ^ 2)) =
        ∫ w, cutoffPhi n w * cutoffPhi n w * f w ^ 2 := by
    apply integral_congr_ae
    filter_upwards with w
    ring
  rw [hmass] at h
  clear hmass
  linear_combination 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * h

private theorem cutoff_weightedLevyTerm_nonneg (f : ℝ → ℝ) (n k : ℕ) :
    0 ≤ weightedLevyTerm (cutoffPhi n) f k := by
  unfold weightedLevyTerm
  apply setIntegral_nonneg measurableSet_Ioi
  intro u _
  exact mul_nonneg (Real.exp_pos _).le (weightedJump_cutoff_nonneg n f u)

private theorem cutoff_weightedLevyTerm_le_energy {x : ℝ} (_hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) (n k : ℕ) :
    weightedLevyTerm (cutoffPhi n) f k ≤ cutoffWeightedEnergy x f n := by
  have hsum := summable_weightedLevyTerm (one_lt_cutoffLevel n)
    (cutoffPhi_isWindow n) hf.smooth hf.even
  have hterm : weightedLevyTerm (cutoffPhi n) f k ≤
      weightedLevyEnergy (cutoffPhi n) f := by
    unfold weightedLevyEnergy
    simpa using hsum.sum_le_tsum {k}
      (fun j _ => cutoff_weightedLevyTerm_nonneg f n j)
  exact hterm.trans (le_add_of_nonneg_right
    (weightedPrimeEnergy_nonneg _ _ _ (cutoffPhi_nonneg n)))

/-- A finite scalar cutoff-energy limit forces integrability of every full
Pólya exponential component. -/
theorem fullWeightedLevyIntegrand_integrableOn {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) (k : ℕ) :
    IntegrableOn
      (fun u : ℝ => Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) *
        weightedJump Phi f u) (Set.Ioi (0 : ℝ)) := by
  let G : ℕ → ℝ → ℝ := fun n u =>
    Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * weightedJump (cutoffPhi n) f u
  let F : ℝ → ℝ := fun u =>
    Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * weightedJump Phi f u
  let D : ℝ := weilForm x (fun w => Phi w * f w)
    - 2 * poleMoment (fun w => Phi w * f w) ^ 2
    + (1 / 2) * poleMoment (fun w => Phi w * f w ^ 2)
  have hD : Tendsto (cutoffWeightedEnergy x f) atTop (nhds D) := by
    simpa [D] using cutoffWeightedEnergy_tendsto hx hf
  have hDbound : ∀ᶠ n : ℕ in atTop, cutoffWeightedEnergy x f n ≤ D + 1 :=
    ((tendsto_order.1 hD).2 (D + 1) (by linarith)).mono fun _ hn => hn.le
  have hGF : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun n => G n u) atTop (nhds (F u)) := by
    filter_upwards with u
    exact (weightedJump_cutoff_tendsto hf.smooth.continuous
      (isWindow_hasCompactSupport hf) u).const_mul _
  have hG : ∀ n, AEStronglyMeasurable (G n)
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun n =>
    (cutoff_weightedLevyIntegrand_integrableOn hx hf n k).aestronglyMeasurable
  have hlin : liminf
      (fun n => ∫⁻ u, ‖G n u‖ₑ ∂volume.restrict (Set.Ioi (0 : ℝ))) atTop
      ≤ ENNReal.ofReal (D + 1) := by
    apply Filter.liminf_le_of_frequently_le'
    exact hDbound.frequently.mono fun n hn => by
      rw [← ofReal_integral_norm_eq_lintegral_enorm
        (cutoff_weightedLevyIntegrand_integrableOn hx hf n k)]
      apply ENNReal.ofReal_le_ofReal
      calc
        ∫ u, ‖G n u‖ ∂volume.restrict (Set.Ioi (0 : ℝ))
            = weightedLevyTerm (cutoffPhi n) f k := by
                unfold G weightedLevyTerm
                apply integral_congr_ae
                filter_upwards with u
                rw [Real.norm_eq_abs, abs_of_nonneg]
                exact mul_nonneg (Real.exp_pos _).le
                  (weightedJump_cutoff_nonneg n f u)
        _ ≤ cutoffWeightedEnergy x f n :=
          cutoff_weightedLevyTerm_le_energy hx hf n k
        _ ≤ D + 1 := hn
  have hlin_ne : liminf
      (fun n => ∫⁻ u, ‖G n u‖ₑ ∂volume.restrict (Set.Ioi (0 : ℝ))) atTop ≠ ⊤ :=
    (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top).ne
  exact integrable_of_tendsto hGF hG hlin_ne

private theorem cutoff_weightedLevyTerm_monotone {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) (k : ℕ) :
    Monotone (fun n => weightedLevyTerm (cutoffPhi n) f k) := by
  intro m n hmn
  unfold weightedLevyTerm
  apply setIntegral_mono
  · exact cutoff_weightedLevyIntegrand_integrableOn hx hf m k
  · exact cutoff_weightedLevyIntegrand_integrableOn hx hf n k
  · intro u
    exact mul_le_mul_of_nonneg_left
      ((weightedJump_cutoff_monotone hf.smooth.continuous
        (isWindow_hasCompactSupport hf) u) hmn) (Real.exp_pos _).le

/-- Each cutoff exponential component converges to the corresponding full
Pólya component. -/
theorem weightedLevyTerm_cutoff_tendsto {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) (k : ℕ) :
    Tendsto (fun n => weightedLevyTerm (cutoffPhi n) f k) atTop
      (nhds (fullWeightedLevyTerm f k)) := by
  unfold weightedLevyTerm fullWeightedLevyTerm
  apply integral_tendsto_of_tendsto_of_monotone
  · exact fun n => cutoff_weightedLevyIntegrand_integrableOn hx hf n k
  · exact fullWeightedLevyIntegrand_integrableOn hx hf k
  · filter_upwards with u
    intro m n hmn
    exact mul_le_mul_of_nonneg_left
      ((weightedJump_cutoff_monotone hf.smooth.continuous
        (isWindow_hasCompactSupport hf) u) hmn) (Real.exp_pos _).le
  · filter_upwards with u
    exact (weightedJump_cutoff_tendsto hf.smooth.continuous
      (isWindow_hasCompactSupport hf) u).const_mul _

private theorem fullWeightedLevyTerm_nonneg (f : ℝ → ℝ) (k : ℕ) :
    0 ≤ fullWeightedLevyTerm f k := by
  unfold fullWeightedLevyTerm
  apply setIntegral_nonneg measurableSet_Ioi
  intro u _
  exact mul_nonneg (Real.exp_pos _).le
    (weightedJump_nonneg Phi f RHClose.PhiPositivity.phiNonneg_holds u)

/-- The full Pólya weighted Lévy components form a summable series.  Finiteness
is deduced from the finite scalar cutoff-energy limit rather than assumed. -/
theorem summable_fullWeightedLevyTerm {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Summable (fullWeightedLevyTerm f) := by
  let D : ℝ := weilForm x (fun w => Phi w * f w)
    - 2 * poleMoment (fun w => Phi w * f w) ^ 2
    + (1 / 2) * poleMoment (fun w => Phi w * f w ^ 2)
  have hD : Tendsto (cutoffWeightedEnergy x f) atTop (nhds D) := by
    simpa [D] using cutoffWeightedEnergy_tendsto hx hf
  apply summable_of_sum_le (fullWeightedLevyTerm_nonneg f)
  intro s
  have hs : Tendsto
      (fun n => ∑ k ∈ s, weightedLevyTerm (cutoffPhi n) f k) atTop
      (nhds (∑ k ∈ s, fullWeightedLevyTerm f k)) :=
    tendsto_finset_sum s fun k _ => weightedLevyTerm_cutoff_tendsto hx hf k
  apply le_of_tendsto_of_tendsto' hs hD
  intro n
  have hsum := summable_weightedLevyTerm (one_lt_cutoffLevel n)
    (cutoffPhi_isWindow n) hf.smooth hf.even
  calc
    ∑ k ∈ s, weightedLevyTerm (cutoffPhi n) f k
        ≤ weightedLevyEnergy (cutoffPhi n) f := by
          unfold weightedLevyEnergy
          exact hsum.sum_le_tsum s
            (fun k _ => cutoff_weightedLevyTerm_nonneg f n k)
    _ ≤ cutoffWeightedEnergy x f n := le_add_of_nonneg_right
      (weightedPrimeEnergy_nonneg _ _ _ (cutoffPhi_nonneg n))

/-- Removing the Pólya cutoff commutes with the entire weighted Lévy series. -/
theorem weightedLevyEnergy_cutoff_tendsto {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun n => weightedLevyEnergy (cutoffPhi n) f) atTop
      (nhds (fullWeightedLevyEnergy f)) := by
  have hsum := summable_fullWeightedLevyTerm hx hf
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n k => weightedLevyTerm (cutoffPhi n) f k)
    (g := fullWeightedLevyTerm f) (bound := fullWeightedLevyTerm f)
    hsum (weightedLevyTerm_cutoff_tendsto hx hf) ?_
  · simpa only [weightedLevyEnergy, fullWeightedLevyEnergy] using ht
  · filter_upwards with n
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_weightedLevyTerm_nonneg f n k)]
    exact (cutoff_weightedLevyTerm_monotone hx hf k).ge_of_tendsto
      (weightedLevyTerm_cutoff_tendsto hx hf k) n

#print axioms RHClose.PolyaLevyEnergyLimit.fullWeightedLevyTerm
#print axioms RHClose.PolyaLevyEnergyLimit.fullWeightedLevyEnergy
#print axioms RHClose.PolyaLevyEnergyLimit.cutoff_weightedLevyIntegrand_integrableOn
#print axioms RHClose.PolyaLevyEnergyLimit.fullWeightedLevyIntegrand_integrableOn
#print axioms RHClose.PolyaLevyEnergyLimit.weightedLevyTerm_cutoff_tendsto
#print axioms RHClose.PolyaLevyEnergyLimit.summable_fullWeightedLevyTerm
#print axioms RHClose.PolyaLevyEnergyLimit.weightedLevyEnergy_cutoff_tendsto

end RHClose.PolyaLevyEnergyLimit
