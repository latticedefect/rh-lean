import RiemannHypothesis.ZeroSideForm
import RiemannHypothesis.FlankStep
import RiemannHypothesis.WidthInduction
import RiemannHypothesis.TheClose
import RiemannHypothesis.GroundState
import RiemannHypothesis.KappaNoncollapsing
import RiemannHypothesis.StabilityBand
import RiemannHypothesis.FiniteCertificate
import RiemannHypothesis.BandKernel
import RiemannHypothesis.Phi4Scalar
import RiemannHypothesis.Oscillator
import RiemannHypothesis.PolyaKernel
import RiemannHypothesis.PolyaKernelSchwartz
import RiemannHypothesis.PolyaTransform
import RiemannHypothesis.HurwitzZeros
import ClassicalRH.LeeYang
import RiemannHypothesis.LeeYangBridge
import RiemannHypothesis.ThetaLeeYang
import RiemannHypothesis.PrimonGasLeeYang
import RiemannHypothesis.PairCorrelationFinite
import RiemannHypothesis.PairCorrelationKey
import RiemannHypothesis.PairCorrelationBessel

/-!
# RHClose.Drive — what is being driven (S-series, 2026-09-02/03)

Imported, not restated. In scope:

* zero side: `zeroForm`, `zeroBilinear`, `IsNullOnZeros`, `cutIn`/`cutOut`,
  `zeroForm_eq_weilForm`, `zeroForm_cutIn_eq_cutOut` (ZeroSideForm.lean, S6).
* width: `FlankStep.stability_step` (H-276); `StepCondition`, `rung`, `rh_of_base_and_step`
  (WidthInduction.lean, S8); `StepClosure`, `stability_of_step_closure`,
  `stability_unconditional_band` (TheClose.lean, S10).
* ground energy: `GroundState` (energy, `weilForm_eq_energy_sub`); `groundEnergy`,
  `stabilityAt_iff_groundEnergy_nonneg`, `groundEnergy_antitone`, `KappaLaw`, `rh_of_kappaLaw`
  (KappaNoncollapsing.lean, S11).
* the band: `StabilityBand`, `FiniteCertificate.headCertificate_of_finite` (script 265 discharges
  it to 4.99); `BandKernel.stability_band_299` under its two numeric hypotheses (S9).
* the φ⁴ scalar: `Phi4Scalar` (`btv_nullspace_unique`, `QE_nonneg`, `rh_of_level_identity`; S7).
* Pólya's Φ: `Oscillator` (A†A = −∂² + ¼); `PolyaKernel.Phi`; `PolyaKernelSchwartz`
  (evenness, smoothness, two-sided decay, Mellin integrability; S18);
  `PolyaKernel.polyaTransform_holds : mellinWindow Phi ρ = ½·xi ρ`, `polya_isNullOnZeros`,
  `polya_cutIdentity_unconditional`, `groundEnergy_le_tail_unconditional` (PolyaTransform.lean, S20).
* Lee–Yang: `ClassicalRH.LeeYang` (Asano, Ruelle, n-spin, Brandt167 on the circle; S13–S15);
  `HurwitzZeros.im_eq_zero_of_limit`; `LeeYangRepresentation`, `rh_of_leeYangRepresentation`
  (LeeYangBridge.lean); `ThetaZerosLattice`, `theta_zeros_re_half` (ThetaLeeYang.lean, S16);
  `PrimonGasLeeYang` (S19).
* pair correlation: `PCKernel`, `KeyProposition`, `simpleReal`, `pairSum`
  (PairCorrelationFinite.lean, S17); the engine (PairCorrelationKey.lean, S17b);
  `keyProposition_holds`, `simpleReal_ge` (PairCorrelationBessel.lean, S17c).
-/
