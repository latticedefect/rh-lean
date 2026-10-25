import RHClose.PolyaLevyEnergyLimit
import RHClose.PolyaPrimeEnergyLimit
import RHClose.RealRootedClosed

/-!
# The actual infinite Pólya weighted identity and its exact remaining gap

Both infinite energies below have proved summability on the window domain.
Their cutoff limits identify the finite scalar limit without assuming RH.
The pole correction is written with the exact factor `1/8`; its identification
as variance under a normalized measure is not needed for these statements.

The final equivalence states the remaining gap explicitly. It is a
reformulation of RH, not a proof of the gap or a reduction that discards cases.
Strict positivity of Phi makes `g / Phi` a smooth even compact window, so
passing to Pólya-weighted coordinates loses no target windows.

Corpus/API search: `spectral.gap`, `Poincare`, `variance`, `polya_smooth`,
`phi_pos_of_nonneg`, `ContDiff.div`, and `stability_iff_rh` in RHClose,
RiemannHypothesis, ClassicalRH, PrimeNumberTheoremAnd, SpherePacking and
vendored Mathlib. The assembly uses the two new energy-limit modules,
RealRootedClosed's proved positive-series argument, and TheSwing's proved
window Weil criterion. No physical identification enters the hypotheses.
-/

namespace RHClose.PolyaWeightedIdentity

open Filter
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.PolyaMixedCutoff RHClose.PolyaWeightedEnergyLimit
open RHClose.PolyaLevyEnergyLimit RHClose.PolyaPrimeEnergyLimit

/-- The actual full weighted energy, with proved summability on windows
supplied by the two component modules. -/
noncomputable def polyaWeightedEnergy (f : ℝ → ℝ) : ℝ :=
  fullWeightedLevyEnergy f + fullWeightedPrimeEnergy f

/-- The polynomial pole correction. On the even domain this is the intended
normalized variance expression; no probabilistic interpretation is assumed. -/
noncomputable def polyaVarianceCorrection (f : ℝ → ℝ) : ℝ :=
  4 * poleMoment (fun w => Phi w * f w ^ 2)
    - 16 * poleMoment (fun w => Phi w * f w) ^ 2

/-- The full weighted energy is the limit of the already-cancelled cutoffs. -/
theorem cutoffWeightedEnergy_tendsto_full {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (cutoffWeightedEnergy x f) atTop (𝓝 (polyaWeightedEnergy f)) := by
  exact (weightedLevyEnergy_cutoff_tendsto hx hf).add
    (weightedPrimeEnergy_cutoff_tendsto hx hf)

/-- The exact infinite weighted identity for the actual Pólya kernel. -/
theorem weilForm_eq_polyaWeightedEnergy_sub_correction {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    weilForm x (fun w => Phi w * f w) = polyaWeightedEnergy f
      - (1 / 8) * polyaVarianceCorrection f := by
  have h := tendsto_nhds_unique (cutoffWeightedEnergy_tendsto_full hx hf)
    (cutoffWeightedEnergy_tendsto hx hf)
  unfold polyaVarianceCorrection
  linarith

/-- Nonnegativity of both full jump energies. The summability assertions on
windows are separate and have already been proved in the component modules. -/
theorem polyaWeightedEnergy_nonneg (f : ℝ → ℝ) : 0 ≤ polyaWeightedEnergy f := by
  apply add_nonneg
  · exact RHClose.WeightedWeilIdentity.weightedLevyEnergy_nonneg Phi f
      RHClose.PhiPositivity.phiNonneg_holds
  · exact tsum_nonneg (fullWeightedPrimeTerm_nonneg f)

/-- The exact missing bound for a Pólya-weighted window. Qualitative
nonnegativity of the jump energy alone does not imply this inequality. -/
theorem weilForm_polya_mul_nonneg_iff_gap {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    0 ≤ weilForm x (fun w => Phi w * f w) ↔
      (1 / 8) * polyaVarianceCorrection f ≤ polyaWeightedEnergy f := by
  rw [weilForm_eq_polyaWeightedEnergy_sub_correction hx hf]
  exact sub_nonneg

/-- The actual Pólya kernel is strictly positive everywhere. -/
theorem polya_pos_everywhere (w : ℝ) : 0 < Phi w := by
  by_cases hw : 0 ≤ w
  · exact RHClose.RealRootedClosed.phi_pos_of_nonneg hw
  · have hneg : 0 ≤ -w := by linarith
    simpa only [polya_even] using RHClose.RealRootedClosed.phi_pos_of_nonneg hneg

/-- Division by Phi preserves the smooth even compact window domain. -/
theorem polya_quotient_isWindow {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow x (fun w => g w / Phi w) where
  smooth := hg.smooth.div polya_smooth (fun w => ne_of_gt (polya_pos_everywhere w))
  even := by intro w; rw [hg.even, polya_even]
  support := by intro w hw; rw [hg.support w hw, zero_div]

/-- Every target window is exactly recovered from its Pólya quotient. -/
theorem polya_mul_quotient (g : ℝ → ℝ) :
    (fun w => Phi w * (g w / Phi w)) = g := by
  funext w
  have hw := ne_of_gt (polya_pos_everywhere w)
  field_simp [hw]

/-- The sharp inequality still to be proved. It is stated as a proposition,
not introduced as an axiom or an instance. -/
def PolyaGap : Prop :=
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    (1 / 8) * polyaVarianceCorrection f ≤ polyaWeightedEnergy f

/-- This gap on all windows is exactly RH. Neither direction establishes
the gap unconditionally; the quotient bridge ensures no cases are discarded. -/
theorem polyaGap_iff_rh : PolyaGap ↔ RiemannHypothesis.RiemannHypothesis := by
  constructor
  · intro hgap
    apply RiemannHypothesis.TheSwing.stability_iff_rh.mp
    intro x hx g hg
    have hf := polya_quotient_isWindow hg
    have hW := (weilForm_polya_mul_nonneg_iff_gap hx hf).2 (hgap x hx _ hf)
    simpa only [polya_mul_quotient] using hW
  · intro hrh x hx f hf
    apply (weilForm_polya_mul_nonneg_iff_gap hx hf).1
    exact (RiemannHypothesis.TheSwing.stability_iff_rh.mpr hrh)
      x hx _ (polya_mul_isWindow hf)

#print axioms polyaWeightedEnergy
#print axioms polyaVarianceCorrection
#print axioms cutoffWeightedEnergy_tendsto_full
#print axioms weilForm_eq_polyaWeightedEnergy_sub_correction
#print axioms polyaWeightedEnergy_nonneg
#print axioms weilForm_polya_mul_nonneg_iff_gap
#print axioms polya_pos_everywhere
#print axioms polya_quotient_isWindow
#print axioms polya_mul_quotient
#print axioms PolyaGap
#print axioms polyaGap_iff_rh

end RHClose.PolyaWeightedIdentity
