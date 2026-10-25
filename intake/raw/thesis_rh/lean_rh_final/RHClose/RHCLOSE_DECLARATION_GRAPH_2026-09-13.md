# RHClose complete declaration dependency graph

This graph comes from Lean's elaborated environment, not source-text import guesses.
Solid edges are proof/body dependencies; dashed blue edges are type dependencies.

- Declarations: 4044
- Proof/body edges: 14014
- Type edges: 10458
- Theorems whose types mention `RiemannHypothesis`: 59
- Declarations on at least one such theorem's proof-body closure: 633
- Declarations outside every such proof-body closure: 3411

## RH terminal theorems

| theorem | module | proof-body closure | uses sorry directly |
|---|---|---:|---|
| `RHClose.AnthropicFLTTraceAdapter.riemannHypothesis_of_anthropicFLTSecondMomentSupplier` | `RHClose.AnthropicFLTTraceAdapter` | 267 | false |
| `RHClose.ArchDominance.rh_iff_archDominatesComb` | `RHClose.ArchDominance` | 4 | false |
| `RHClose.BanachResidualClosure.rh_of_golden_prime_wave_banachMatch` | `RHClose.BanachResidualClosure` | 145 | false |
| `RHClose.BanachResidualClosure.rh_of_golden_prime_wave_fixedPointMatch` | `RHClose.BanachResidualClosure` | 148 | false |
| `RHClose.BanachResidualClosure.rh_of_golden_prime_wave_ricciScalingMatch` | `RHClose.BanachResidualClosure` | 148 | false |
| `RHClose.DeBruijnNewman.rh_of_H_zero_real_rooted` | `RHClose.DeBruijnNewman` | 3 | false |
| `RHClose.DeBruijnNewman.rh_of_lambda_nonpos` | `RHClose.DeBruijnNewman` | 9 | false |
| `RHClose.DeBruijnStrip.rh_of_lambda_nonpos''` | `RHClose.DeBruijnStrip` | 74 | false |
| `RHClose.GoldenDiagonalPencil.rh_of_golden_windowLiftEstimates` | `RHClose.GoldenDiagonalPencil` | 174 | false |
| `RHClose.GoldenEighth.goldenEdgeGap_iff_rh` | `RHClose.GoldenEighth` | 105 | false |
| `RHClose.GoldenEighth.goldenFamilyGap_iff_rh` | `RHClose.GoldenEighth` | 115 | false |
| `RHClose.GoldenEighth.goldenOrbitGap_iff_rh` | `RHClose.GoldenEighth` | 107 | false |
| `RHClose.GoldenEighth.goldenPhaseGap_iff_rh` | `RHClose.GoldenEighth` | 106 | false |
| `RHClose.GoldenHorizonTraceClose.riemannHypothesis_of_goldenHorizonSecondMomentLimits` | `RHClose.GoldenHorizonTraceClose` | 185 | false |
| `RHClose.GoldenLadder.groundEnergy_nonneg_iff_rh` | `RHClose.GoldenLadder` | 1 | false |
| `RHClose.GoldenLadder.rh_of_goldenStepClosure` | `RHClose.GoldenLadder` | 6 | false |
| `RHClose.GoldenPrimeToothWeight.rh_of_golden_primeToothSpectralFloors` | `RHClose.GoldenPrimeToothWeight` | 220 | false |
| `RHClose.GraphCasimir.rh_iff_casimir_ge_quarter` | `RHClose.GraphCasimir` | 5 | false |
| `RHClose.GraphCasimir.rh_iff_casimir_real` | `RHClose.GraphCasimir` | 4 | false |
| `RHClose.GroundEnergySequence.not_rh_iff_exists_neg` | `RHClose.GroundEnergySequence` | 5 | false |
| `RHClose.GroundEnergySequence.rh_iff_gseq_frequently_nonneg` | `RHClose.GroundEnergySequence` | 6 | false |
| `RHClose.GroundEnergySequence.rh_iff_gseq_nonneg` | `RHClose.GroundEnergySequence` | 4 | false |
| `RHClose.GroundEnergySequence.rh_iff_gseq_nonneg_tail` | `RHClose.GroundEnergySequence` | 6 | false |
| `RHClose.GroundEnergySequence.rh_iff_limit_nonneg` | `RHClose.GroundEnergySequence` | 6 | false |
| `RHClose.GroundEnergySequence.rh_of_exp_lower_bound` | `RHClose.GroundEnergySequence` | 1 | false |
| `RHClose.HankelTower.rh_of_hankel_converges` | `RHClose.HankelTower` | 13 | false |
| `RHClose.InvoluteQToP.rh_of_golden_prime_wave_closure` | `RHClose.InvoluteQToP` | 135 | false |
| `RHClose.InvoluteQToP.rh_of_golden_prime_wave_dirichletMatch` | `RHClose.InvoluteQToP` | 161 | false |
| `RHClose.InvoluteQToP.rh_of_golden_prime_wave_residualMatch` | `RHClose.InvoluteQToP` | 140 | false |
| `RHClose.LaguerrePolya.rh_of_realRootedApprox` | `RHClose.LaguerrePolya` | 3 | false |
| `RHClose.LambdaClass.realRootedApprox_Xi_line_of_rh` | `RHClose.LambdaClass` | 10 | false |
| `RHClose.LambdaClass.rh_iff_lambda'_nonpos` | `RHClose.LambdaClass` | 75 | false |
| `RHClose.LambdaClass.rh_of_lambda'_nonpos` | `RHClose.LambdaClass` | 72 | false |
| `RHClose.LambdaClass.zero_mem_approxTimes_of_rh` | `RHClose.LambdaClass` | 18 | false |
| `RHClose.LeeYangDoor.rh_of_leeYangRepresentationCentered` | `RHClose.LeeYangDoor` | 6 | false |
| `RHClose.LeeYangDoor.rh_of_leeYangRepresentationWeighted` | `RHClose.LeeYangDoor` | 10 | false |
| `RHClose.MoebiusDoor.rh_of_mertensSqrt` | `RHClose.MoebiusDoor` | 41 | false |
| `RHClose.NewmanGeneral.rh_iff_lambdaDN_Phi_nonpos` | `RHClose.NewmanGeneral` | 83 | false |
| `RHClose.NewmanMonotone.rh_of_realRootedApprox_H` | `RHClose.NewmanMonotone` | 31 | false |
| `RHClose.PhotonLine.photon_zeros_iff_rh` | `RHClose.PhotonLine` | 4 | false |
| `RHClose.PolyaSpectralGap.sharpGap_iff_rh` | `RHClose.PolyaSpectralGap` | 100 | false |
| `RHClose.PolyaWeightedIdentity.polyaGap_iff_rh` | `RHClose.PolyaWeightedIdentity` | 81 | false |
| `RHClose.RealRootedClosed.rh_of_lambda_nonpos'` | `RHClose.RealRootedClosed` | 18 | false |
| `RHClose.RealRootedClosed.rh_of_zero_mem` | `RHClose.RealRootedClosed` | 5 | false |
| `RHClose.Reflection.rh_iff_reflect_fixed` | `RHClose.Reflection` | 3 | false |
| `RHClose.SpectralDoor.rh_of_eichlerApprox` | `RHClose.SpectralDoor` | 9 | false |
| `RHClose.SpectralDoor.rh_of_hermitianApprox` | `RHClose.SpectralDoor` | 9 | false |
| `RHClose.SpectralDoor.rh_of_spectralApprox` | `RHClose.SpectralDoor` | 5 | false |
| `RHClose.ThreeColorHalfClose.riemannHypothesis_of_threeColorHorizonLimits` | `RHClose.ThreeColorHalfClose` | 174 | false |
| `RHClose.ToothResolvedCarrier.rh_of_golden_toothResolvedDirichletMatch` | `RHClose.ToothResolvedCarrier` | 159 | false |
| `RHClose.ToothResolvedCarrier.rh_of_golden_toothResolvedWindowLiftEstimates` | `RHClose.ToothResolvedCarrier` | 174 | false |
| `RHClose.WaveDoor.rh_of_Xi_line_realRooted` | `RHClose.WaveDoor` | 1 | false |
| `RHClose.WaveDoor.rh_of_waveAvg_realRooted_all` | `RHClose.WaveDoor` | 6 | false |
| `RHClose.riemann_hypothesis_of_atomic_zero_side` | `RHClose.Main` | 1 | false |
| `RHClose.riemann_hypothesis_of_centered_representation` | `RHClose.Main` | 7 | false |
| `RHClose.riemann_hypothesis_of_representation` | `RHClose.Main` | 1 | false |
| `RHClose.riemann_hypothesis_of_stability` | `RHClose.Main` | 1 | false |
| `RHClose.riemann_hypothesis_of_step_closure` | `RHClose.Main` | 1 | false |
| `RHClose.riemann_hypothesis_of_weighted_representation` | `RHClose.Main` | 11 | false |

## Largest modules by declarations

| module | declarations |
|---|---:|
| `RHClose.InvoluteQToP` | 166 |
| `RHClose.JacquetLanglandsAdelicLift` | 131 |
| `RHClose.AnthropicFLTTraceAdapter` | 102 |
| `RHClose.GoldenInvolutionTowerWeyl` | 95 |
| `RHClose.GoldenHorizonMirrorBoost` | 87 |
| `RHClose.ThetaDegeneracyTooth` | 84 |
| `RHClose.GoldenMetricTraceTransport` | 70 |
| `RHClose.HeckeLOperator` | 68 |
| `RHClose.ToothResolvedCarrier` | 64 |
| `RHClose.CanonicalForm` | 61 |
| `RHClose.InvolutedBornWave` | 54 |
| `RHClose.ThetaZerosLattice` | 53 |
| `RHClose.GoldenEighth` | 53 |
| `RHClose.GoldenFrickeScaleReflection` | 49 |
| `RHClose.GoldenHorizonRelativeKernel` | 46 |
| `RHClose.GoldenDiagonalPencil` | 44 |
| `RHClose.BrandtUnitary` | 44 |
| `RHClose.SignedMetricCovariantGolden` | 43 |
| `RHClose.OctantUniformQuotient` | 42 |
| `RHClose.PressurePseudoinverse` | 41 |
| `RHClose.MoebiusDoor` | 41 |
| `RHClose.GoldenGamma2Parallelogram` | 40 |
| `RHClose.DeBruijnBudget` | 40 |
| `RHClose.FrobeniusTrace` | 40 |
| `RHClose.PressureBesselSupplier` | 37 |
| `RHClose.PointSampleTransferObstruction` | 37 |
| `RHClose.HomShellArithmetic167` | 37 |
| `RHClose.KerrPackingInterference` | 34 |
| `RHClose.GoldenPrimeToothWeight` | 33 |
| `RHClose.StripApproxAlgebra` | 33 |
| `RHClose.DeBruijnGeneral` | 32 |
| `RHClose.CompleteWaveTraceStitch` | 31 |
| `RHClose.ThreeColorHalfClose` | 31 |
| `RHClose.HeckeEnergyGram` | 29 |
| `RHClose.GoldenWindowAdapter` | 29 |
| `RHClose.WidthWard` | 28 |
| `RHClose.GoldenHorizonTraceClose` | 27 |
| `RHClose.DeBruijnStrip` | 25 |
| `RHClose.TypedDoorUnsatisfiable` | 25 |
| `RHClose.MetricCovariantGolden` | 25 |

## Generated artifacts

- `RHCLOSE_DECLARATION_GRAPH_2026-09-13.json`: exact declaration inventory and edges
- `RHCLOSE_DECLARATION_GRAPH_2026-09-13_all.dot`: complete declaration graph
- `RHCLOSE_DECLARATION_GRAPH_2026-09-13_rh_terminal_cone.dot`: all RH-terminal type/proof cones
