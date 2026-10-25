import RHClose.PolyaCutoffMoments
import RHClose.PolyaWeightedJumpLimit
import RHClose.WeightedWeilIdentity

/-!
# The finite scalar limit of the cancelled Pólya cutoff energies

For a fixed smooth even compact window `f`, the cutoff weighted energies
converge to the exact expression obtained from the Weil form, the Pólya pole
moment, and the vanishing mixed remainder. This proves finiteness and
nonnegativity of that scalar limit. Identification with the infinite weighted
Lévy and prime energies requires additional integral/series limit arguments;
no such identification or spectral gap is assumed here.

Corpus search: `poleMoment.*Phi`, `weighted.*tendsto`, `cutoff.*stabil`, and
`isWindow_mono` across RHClose, RiemannHypothesis, ClassicalRH,
PrimeNumberTheoremAnd, SpherePacking, and vendored Mathlib. The support and
level reductions use PairGramExpansion and FlankStep; the analytic inputs
are the accepted PolyaMixedCutoff and PolyaCutoffMoments theorems.
-/

namespace RHClose.PolyaWeightedEnergyLimit

open MeasureTheory Filter
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RiemannHypothesis.PairGramExpansion
open RHClose.PolyaMixedCutoff RHClose.PolyaCutoffMoments
open RHClose.PolyaWeightedJumpLimit RHClose.WeightedWeilIdentity

/-- Total weighted cutoff energy, with the diagonal cancellation performed
inside each Lévy and prime term before the cutoff is removed. -/
noncomputable def cutoffWeightedEnergy (x : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  weightedLevyEnergy (cutoffPhi n) f
    + weightedPrimeEnergy (max x (cutoffLevel n)) (cutoffPhi n) f

/-- Multiplication by the smooth even Pólya kernel preserves a fixed window. -/
theorem polya_mul_isWindow {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    IsWindow x (fun w => Phi w * f w) where
  smooth := polya_smooth.mul hf.smooth
  even := by intro w; rw [polya_even, hf.even]
  support := by intro w hw; rw [hf.support w hw, mul_zero]

/-- The squared companion factor also remains in the same fixed window. -/
theorem polya_mul_sq_isWindow {x : ℝ} {f : ℝ → ℝ} (hf : IsWindow x f) :
    IsWindow x (fun w => Phi w * f w ^ 2) where
  smooth := polya_smooth.mul (hf.smooth.pow 2)
  even := by intro w; rw [polya_even, hf.even]
  support := by intro w hw; rw [hf.support w hw]; simp

/-- Once the flat cutoff core contains the fixed window, only the cutoff's
pole moment and the actual mixed Weil remainder still vary in the identity. -/
theorem eventually_cutoffWeightedEnergy_eq {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    ∀ᶠ n : ℕ in atTop,
      cutoffWeightedEnergy x f n = weilForm x (fun w => Phi w * f w)
        - 2 * poleMoment (fun w => Phi w * f w) ^ 2
        + 2 * poleMoment (cutoffPhi n) * poleMoment (fun w => Phi w * f w ^ 2)
        - PairGram.weilFormBilinear (max x (cutoffLevel n)) (cutoffPhi n)
          (fun w => Phi w * f w ^ 2) := by
  have hfc := isWindow_hasCompactSupport hf
  filter_upwards [eventually_cutoffPhi_mul_eq_of_hasCompactSupport hfc,
    eventually_cutoffPhi_mul_sq_eq_of_hasCompactSupport hfc] with n hgn hhn
  have hxN : 1 < max x (cutoffLevel n) := hx.trans_le (le_max_left _ _)
  have hphi := isWindow_mono (one_lt_cutoffLevel n) (le_max_right x _)
    (cutoffPhi_isWindow n)
  have hident := weilForm_mul_eq_weighted_with_remainder hxN hphi hf.smooth hf.even
  rw [hgn, hhn, weilForm_eq_of_isWindow_le hx (le_max_left _ _)
    (polya_mul_isWindow hf)] at hident
  unfold cutoffWeightedEnergy
  linarith

/-- The total cancelled cutoff energy has a finite limit with the exact pole
correction. This is unconditional and does not assert the RH-strength gap. -/
theorem cutoffWeightedEnergy_tendsto {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (cutoffWeightedEnergy x f) atTop
      (𝓝 (weilForm x (fun w => Phi w * f w)
        - 2 * poleMoment (fun w => Phi w * f w) ^ 2
        + (1 / 2) * poleMoment (fun w => Phi w * f w ^ 2))) := by
  have hrem := weilFormBilinear_cutoff_tendsto_zero hx (polya_mul_sq_isWindow hf)
  have hmom := (poleMoment_cutoffPhi_tendsto.const_mul 2).mul_const
    (poleMoment (fun w => Phi w * f w ^ 2))
  have hlim := ((tendsto_const_nhds (x := weilForm x (fun w => Phi w * f w)
    - 2 * poleMoment (fun w => Phi w * f w) ^ 2)).add hmom).sub hrem
  have hlim' : Tendsto
      (fun n => weilForm x (fun w => Phi w * f w)
        - 2 * poleMoment (fun w => Phi w * f w) ^ 2
        + 2 * poleMoment (cutoffPhi n) * poleMoment (fun w => Phi w * f w ^ 2)
        - PairGram.weilFormBilinear (max x (cutoffLevel n)) (cutoffPhi n)
          (fun w => Phi w * f w ^ 2)) atTop
      (𝓝 (weilForm x (fun w => Phi w * f w)
        - 2 * poleMoment (fun w => Phi w * f w) ^ 2
        + (1 / 2) * poleMoment (fun w => Phi w * f w ^ 2))) := by
    convert hlim using 1
    norm_num
  apply hlim'.congr'
  filter_upwards [eventually_cutoffWeightedEnergy_eq hx hf] with n hn
  exact hn.symm

/-- Each cutoff energy is nonnegative because its weight is nonnegative. -/
theorem cutoffWeightedEnergy_nonneg (x : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    0 ≤ cutoffWeightedEnergy x f n :=
  add_nonneg (weightedLevyEnergy_nonneg _ _ (cutoffPhi_nonneg n))
    (weightedPrimeEnergy_nonneg _ _ _ (cutoffPhi_nonneg n))

/-- Passing nonnegativity to the finite scalar limit gives the unconditional
pole-corrected lower bound. Its right side need not be nonnegative. -/
theorem weilForm_polya_mul_lower_bound {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    2 * poleMoment (fun w => Phi w * f w) ^ 2
      - (1 / 2) * poleMoment (fun w => Phi w * f w ^ 2)
      ≤ weilForm x (fun w => Phi w * f w) := by
  have h := ge_of_tendsto (cutoffWeightedEnergy_tendsto hx hf)
    (Filter.Eventually.of_forall (cutoffWeightedEnergy_nonneg x f))
  linarith

#print axioms cutoffWeightedEnergy
#print axioms polya_mul_isWindow
#print axioms polya_mul_sq_isWindow
#print axioms eventually_cutoffWeightedEnergy_eq
#print axioms cutoffWeightedEnergy_tendsto
#print axioms cutoffWeightedEnergy_nonneg
#print axioms weilForm_polya_mul_lower_bound

end RHClose.PolyaWeightedEnergyLimit
