import RHClose.Core
import RHClose.Drive
import RHClose.PolyaCasimir
import RHClose.ThetaKernelTransform
import RHClose.Main
import RHClose.Gate
import RHClose.LeeYangDoor
import RHClose.PrimonFerromagnet
import RHClose.WidthWard
import RHClose.HeckeLiterals167
import RHClose.ThetaZerosLattice
import RHClose.TypedDoorUnsatisfiable
import RHClose.MoebiusDoor
import RHClose.WardPositivity
import RHClose.GoldenLadder
import RHClose.Reflection
import RHClose.LaguerrePolya
import RHClose.AngleFamilies
import RHClose.SpectralDoor
import RHClose.DeBruijnNewman
import RHClose.GraphCasimir
import RHClose.CasimirHinge
import RHClose.CasimirTransport
import RHClose.CasimirPlaces
import RHClose.CasimirHeat
import RHClose.CasimirHub
import RHClose.Interlacing
import RHClose.HankelTower
import RHClose.HankelGrowth
import RHClose.BoundedSpectrumObstruction
import RHClose.GroundEnergySequence
import RHClose.LevyFloor
import RHClose.ArchDominance
import RHClose.CombCeiling
import RHClose.RuellePencil
import RHClose.ThetaBridge
import RHClose.PhiPositivity
import RHClose.PoleCombLimit
import RHClose.CosTransformBridge
import RHClose.BochnerWindow
import RHClose.ArchKernel45
import RHClose.ScaffoldTmRetired
import RHClose.SquareWaveConvergence
import RHClose.Curves.RiemannHypothesisHEC
import RHClose.HeckeLOperator
import RHClose.BrandtUnitary
import RHClose.PhotonLine
import RHClose.RealRootedClosed
import RHClose.FrobeniusTrace
import RHClose.NewmanMonotone
import RHClose.WaveDoor
import RHClose.StripApproxAlgebra
import RHClose.XiStripApprox
import RHClose.DeBruijnBudget
import RHClose.BudgetRootReality
import RHClose.BudgetPositiveRoot
import RHClose.BudgetReduction
import RHClose.DeBruijnStrip
import RHClose.LambdaClass
import RHClose.PhaseDoor
import RHClose.DeBruijnGeneral
import RHClose.CanonicalForm
import RHClose.NewmanGeneral
import RHClose.PolyaSpectralGap
import RHClose.GoldenEighth
import RHClose.InvoluteQToP
import RHClose.BanachResidualClosure
import RHClose.GlobalWaveTraceEnergy
import RHClose.GlobalTraceMomentObstruction
import RHClose.GlobalBornSquareChannel
import RHClose.InvolutedBornWave
import RHClose.CompleteWaveTraceStitch
import RHClose.GoldenHorizonTraceClose
import RHClose.KerrPackingInterference
import RHClose.GoldenWeylPhotonSpinor
import RHClose.GoldenWeylVarianceDensity
import RHClose.OctantGoldenBridge
import RHClose.OctantUniformQuotient
import RHClose.OctantMatchingEnergy
import RHClose.AlphaFullSpectrumAssembly
import RHClose.OctantCompleteWaveStitch
import RHClose.MetricCovariantGolden
import RHClose.OctantGoldenMetricStitch
import RHClose.FaceBrandtMetric167
import RHClose.FrickeOddGoldenTransport167
import RHClose.PentagonalGoldenShell
import RHClose.ArithmeticOctantPrimeShells
import RHClose.KreinCharacterCancellation
import RHClose.KreinColorHalves
import RHClose.GoldenMetricTraceTransport
import RHClose.SignedMetricCovariantGolden
import RHClose.GoldenWaveShellBridge
import RHClose.GoldenPairVariance
import RHClose.GoldenFrickeScaleReflection
import RHClose.GoldenGamma2LocalObstruction
import RHClose.GoldenGamma2Parallelogram
import RHClose.GoldenPackingCombOperator
import RHClose.GoldenPackingLogShift
import RHClose.GoldenHorizonRelativeKernel
import RHClose.GoldenHorizonVarianceQuadrature
import RHClose.GoldenHorizonCovarianceQuadrature
import RHClose.AnthropicFLTTraceAdapter
import RHClose.PhotonWardCentering
import RHClose.JacquetLanglandsAdelicLift
import RHClose.CanonicalHeckePacketTrace
import RHClose.CanonicalWickTrace
import RHClose.WickCovariance
import RHClose.ThreeColorHalfClose
import RHClose.GoldenHorizonWeylShares
import RHClose.GoldenHorizonMirrorBoost
import RHClose.GoldenInvolutionTowerWeyl
import RHClose.GlobalPeterssonLift
import RHClose.GoldenDiagonalPencil
import RHClose.GoldenWindowAdapter
import RHClose.ProfileEdgeVariance
import RHClose.ToothResolvedCarrier
import RHClose.GoldenPrimeToothWeight
import RHClose.ThetaDegeneracyTooth
import RHClose.PressureToothEstimate
import RHClose.PressurePseudoinverse
import RHClose.PressureBesselSupplier
import RHClose.EisensteinFricke

/-!
# RHClose — the clean base for the RH close

Work on the Riemann Hypothesis happens in this library and nowhere else. It owns no
mathematics of its own yet: it IMPORTS the pieces it stands on from `RiemannHypothesis/`
and `ClassicalRH/` (never copies them, never edits them). Every path explored in those
trees stays where it is, untouched; when a piece is needed here it is imported.
Exception (Tom, 2026-09-04): an EXTERNAL corpus that lives at a different toolchain pin may be
vendored verbatim under `RHClose/<Name>/` with a provenance header and every port delta recorded
in that header — first instance `RHClose/Curves/` (Bombieri–Stepanov, from `lean_2`).

* `RHClose.Core`  — the statement, the Weil form, the kernel equivalences, the explicit
  formula, the knife, the criterion: the frame every close lives in.
* `RHClose.PolyaCasimir` — brick 1: `2Φ = −½(−∂²+¼)K`, the theta kernel `K > 0`, in the kernel.
* `RHClose.CasimirHinge` — one Casimir at every place (2026-09-22): `A†A cosh(a·) = casimir(½+a)·cosh(a·)`;
  the Brandt eigenvalue is that eigenfunction at `log q`; route 3's Sturm operator is `PolyaCasimir`'s Liouville
  gauge with the `¼` floor; the Pólya density's transform is de Bruijn's (7.4); `archKernel` is a Casimir resolvent
  sum over the trivial zeros (`termK_eq_resolvent`, `archKernel_eq_archCasimir`), with the photon pole at `C = 0`.
* `RHClose.CasimirTransport` — the July `Transport.TransportHypothesis` in Casimir form (2026-09-23):
  `((i(2z−1))² + 1)/4 = casimir z`, so `B = (A² + 1)/4` is symmetric, bounded below by `¼` by construction
  (`re_inner_casimirOf_ge`), and `rh_of_casimirTransport` gives RH from the Casimir form alone.
* `RHClose.CasimirPlaces` — one Casimir at every place (2026-09-23): `ξ = −½·casimir·Λ`; the Ward photon
  eigenvalue `σ₁(p) = p+1` is `iharaEig p 0` (Casimir `0`); the pole moment is the overlap with the ground
  state `cosh(w/2)`; Ramanujan `|λ| ≤ 2√q` ⟺ tempered Ihara parameter with Casimir `≥ ¼` (`ramanujan_iff_casimir_floor`).
* `RHClose.CasimirHeat` — route 3's heat flow in Casimir coordinates (2026-09-23): a strip's level is
  `casimir(½+Δ) = ¼ − Δ²`; heat time `t` raises it by `2t` (`deBruijn_strip_casimir`); the photon strip is at `0`,
  the floor `¼` is width `0`, and `photon_step_to_floor` is `realRootedApprox_H_eighth` with `1/8 = (¼ − 0)/2`.
* `RHClose.CasimirHub` — the `¼` Casimir floor in the RH hub (2026-09-23): `CasimirFloor` ↔ RH ↔ `PolyaGap` ↔ `SharpGap`
  ↔ ground energy `≥ 0` ↔ `Λ' ≤ 0` ↔ `LambdaDN Φ ≤ 0` ↔ `ArchDominatesComb`; a floor-level strip at `t = 0` and the
  Casimir transport each give it.
* `RHClose.ThetaKernelTransform` — brick 2: `mellinWindow K ρ = Λ(ρ)` for `Re ρ > 1` (Riemann's
  integral) and `ξ(ρ) = ½ρ(ρ−1)·mellinWindow K ρ` there.
* `RHClose.Main`  — the final theorem with the joint in its type (two coordinate systems).
* `RHClose.Gate`  — `#print axioms` on everything the base stands on, run at build time.
* `RHClose.Curves` — the finite-field Riemann Hypothesis for hyperelliptic curves
  (`riemann_hypothesis_hec`, Bombieri–Stepanov; math-inc/RiemannHypothesisCurves via `lean_2`),
  eight files vendored 2026-09-04, pure trio at this pin. Its three legs — dimension count,
  divisor-degree identity, Frobenius commutation — are the template `PROOF-PATH.md §7` names.
* `RHClose.HeckeLOperator` — THE OPERATOR, tower form (2026-09-05, 13/13 pure trio): `HeckeTower H N`,
  `heckeL S s = Σ_{(n,N)=1} n^{−s} T_n`, and `heckeL_photon_zeta : L(s) 𝟙 = (1 − N^{−s})(1 − N^{1−s}) ζ(s)ζ(s−1) 𝟙`
  — ζ's zeros are the operator's singular points on the photon line. `PROOF-PATH.md §9`.
* `RHClose.BrandtUnitary` — THE OPERATOR ITSELF (2026-09-05, 19/19): `U t = exp(−(it)•S)` on the
  Eichler-symmetrized `B₂(167)`: group law, unitarity, `hasDerivAt_U` (Schrödinger), phases on the circle,
  `U_mulVec_psi : U t ψ = e^{−3it} ψ` (Ward = time), `frequency_gap` (3 − 2√2, computation-grade via
  SharpRamanujan167), Fricke symmetry, similarity to `e^{−iB₂t}`, `heat_trace_pos`.
* `RHClose.PhotonLine` — THE PHOTON LINE (2026-09-05, 10/10): `photonCompleted s = Λ(s)Λ(s−1)`, its Fricke symmetry
  `s ↦ 2−s`, and **`photon_zeros_iff_rh : RiemannHypothesis ↔ ∀ s, 0 < Re s < 2 → s ≠ 1 → photonCompleted s = 0 →
  |Re s − 1| = ½`** — RH as the photon's displacement of exactly ½ from the cusp centre, pure trio; locally at
  `p = 2` the photon's pencil roots at `Re s = 0, 1` and every cusp pencil's at `Re s = ½` (computation-grade via
  SharpRamanujan167). An equivalence, not a proof.
* `RHClose.RealRootedClosed` — the de Bruijn–Newman door sharpened (2026-09-05, 4/4): `realRootedTimes_isClosed`
  (Hurwitz + the majorant) and `polyaTransform_holds` retire the two non-classical hypotheses, so
  `rh_of_lambda_nonpos' : NewmanMonotone → DeBruijnLargeTime → Λ ≤ 0 → RH` cites de Bruijn 1950 and Newman 1976 only.
* `RHClose.FrobeniusTrace` — THE OPERATOR EXPONENTIATES THE TRACE OF FROBENIUS (2026-09-05, 12/12): the companion
  `F_p = [[T_p, −p],[1, 0]]` over the Hecke ring, `Tr(F_p^k) = α^k + ᾱ^k` as Mathlib's first-kind Dickson polynomial in `T_p`
  (`trace_frobenius_pow`), the tower as the second kind, Newton's identity `(Σ Tr F^k X^k)(1 − T_pX + pX²) = T_pX − 2pX²` and
  `frobSeries_eq` (the Frobenius trace series is the log-derivative of the Euler factor, as a finite identity), the photon's
  `Tr(F_p^k)𝟙 = (1 + p^k)𝟙` and companion charpoly `(X−1)(X−p)`; all pure trio.
* `RHClose.NewmanMonotone` — NEWMAN'S MONOTONICITY ON THE APPROXIMATION CLASS (2026-09-05, 18/18 after one statement
  correction, no Hadamard): Hermite–Poulain over `ℂ[X]`, `f ↦ f + a f'` and `f ↦ f − c f''` on `RealRootedApprox`, the Trotter
  approximants of the flow converge to `H_{t₀+c}`, closure under locally uniform limits; `newmanMonotone_approx : t₀ ≤ t →
  RealRootedApprox (H t₀) → RealRootedApprox (H t)`; the door `rh_of_realRootedApprox_H : t₀ ≤ 0 → RealRootedApprox (H t₀) → RH`;
  the classical `NewmanMonotone` from the one named hypothesis (the Hadamard direction). All pure trio.
* `RHClose.WaveDoor` — THE WAVE DOOR (2026-09-05, 9/9): `F_a(s) = ξ(s−a) + ξ(s+a)`; `rh_of_waveAvg_realRooted_all : (∀ a > 0,
  F_a real-rooted) → RH` by Hurwitz alone; de Bruijn's Theorem 3 (disc-free) on `ℝ[X]`, the strip class `StripApprox Δ`, and (7.4)
  `ξ(s−½)+ξ(s+½)` on the line modulo `StripApprox ½ Xi_line`. RH and de Bruijn's theorem are the `a = 0`, `a = ½` endpoints. Pure trio.
* `RHClose.StripApproxAlgebra` — the strip class algebra (2026-09-05, 10/10): `StripApprox Δ` monotone, closed under products,
  finite products, locally uniform limits; contains `e^{az}`, the genus-1 real and conjugate-pair factors; `StripApprox 0 →
  RealRootedApprox`. The closure properties de Bruijn 1950 §3 uses without comment. Pure trio.
* `RHClose.XiStripApprox` — DE BRUIJN'S THEOREM 6 FOR ξ AND HIS (7.4), UNCONDITIONAL (2026-09-05, 13/13): `stripApprox_half_Xi_line :
  StripApprox (1/2) Xi_line` assembled on the kernel's own Hadamard product (`RiemannHypothesis/Hadamard.lean`); hence
  `deBruijn_seven_four : ∀ z, waveAvg (1/2) Xi_line z = 0 → z.im = 0` — `ξ(s−½) + ξ(s+½)` has all its zeros on `Re s = ½`,
  no hypothesis. Pure trio.
* `RHClose.DeBruijnBudget` — THE QUANTITATIVE WAVE DOOR (2026-09-05, 6/8): `waveAvg_Xi_line_strip : ∀ a ∈ (0, ½], zeros of
  ξ(s−a)+ξ(s+a) in |Re s − ½| ≤ √(¼ − a²)`, unconditional (de Bruijn Theorem 5 on the class); the Hecke height-Gram shape,
  `heightGram_photon_sq` (the photon Gram is `(Σ g σ₁)²`, the Rankin–Selberg obstruction as a theorem). Targets left: de Bruijn's
  Theorems 26/27 (the coupling budget): finite-product admissibility is proved; the integral-transform conclusions remain open.
* `RHClose.BudgetRootReality`, `BudgetPositiveRoot`, `BudgetReduction` — the polynomial reduction for normalized finite products
  (2026-09-06): `P' − 2λXP` has only real zeros and exactly one nonnegative root `a ∈ [0,1]`; its sign-adjusted quotient
  has the same degree as P, only negative real zeros, positive values on `[0,∞)`, and no larger logarithmic derivative there.
  The explicit positive sum also covers empty products, repeated factors, and `a = 1`. No transform target is invoked.
* `RHClose.DeBruijnStrip` — DE BRUIJN'S THEOREM FOR ζ, NO CITATION (2026-09-05, 15/15): Theorem 13 on the strip class
  (`deBruijn_strip`, each cosh factor one `waveAvg`), `realRootedApprox_H_eighth`, `lambda_le_eighth : Λ ≤ ⅛` (our normalisation,
  ½ in Rodgers–Tao's), `deBruijnLargeTime_holds`; the door `rh_of_lambda_nonpos'' : NewmanMonotone → Λ ≤ 0 → RH`, one classical
  citation left (Newman 1976 on RealRootedTimes = the Hadamard direction at general t). Pure trio.
* `RHClose.LambdaClass` — **`RH ↔ Λ' ≤ 0`, PURE TRIO, NO CITATION** (2026-09-05): `Lambda' := sInf {t | RealRootedApprox (H t)}`;
  `rh_iff_lambda'_nonpos`; `rh_of_lambda'_nonpos`; `lambda'_le_eighth`; `realRootedApprox_Xi_line_of_rh` (Hadamard at Δ = 0 for ξ, via
  `XiStripApprox.stripApprox_Xi_line_of_bound`). In-file sorry: `lambda_le_lambda'` (needs Newman's Λ > −∞; not on the door).
* `RHClose.PhaseDoor` — the phase operator algebra (2026-09-05, 9/9): de Bruijn's Theorems 3/4/5 with a unit phase on the strip class
  (`stripApprox_phaseAvg`, `stripApprox_phaseIter`), the `i sinh` and `cosh − c` strong universal factors of his §6. Pure trio. Remaining
  work for Theorems 26/27 includes his Lemma 3 (uniform strip; Gamma/Bessel asymptotics) and the integral/class assembly.
* `RHClose.DeBruijnGeneral` — de Bruijn's Theorem 13 for every super-Gaussian kernel (2026-09-05, 11/11): `deBruijn_thm13`,
  `phi_superGaussian`, `H_eq_transform_heat_Phi`; the kernel-agnostic heat theorem for Theorem 28 and Lee–Yang site measures. Pure trio.
* `RHClose.CanonicalForm` — the genus-1 canonical form, `cos`/`sin` in the class, Rodgers–Tao's Gaussian average (2026-09-06, 21/21):
  `stripApprox_exp_neg_sq` (`e^{−Bz²}`, `B ≥ 0`), `realRootedApprox_cos`/`_sin` (binomial approximants = `phaseAvg` of `Xⁿ`; Mathlib's Euler
  product is pointwise only), `realRootedApprox_of_canonical` (Lieb–Sokal 3.4 / Newman–Wu 13 "⇐"), `H_eq_gaussian_avg : t' < t → H t' z =
  ∫ G_{t−t'}(y) H t (z+y) dy` (RT (14)–(15) in our normalisation: backward in `t` is heat forward). Pure trio.
* `RHClose.NewmanGeneral` — NEWMAN'S MONOTONICITY FOR EVERY SUPER-GAUSSIAN KERNEL (2026-09-06, 15/15): `newmanMonotone_approx_general :
  SuperGaussian K → c₀ ≤ c → RealRootedApprox (transform (heat c₀ K)) → RealRootedApprox (transform (heat c K))` (Trotter steps `f ↦ f − (c/n)f''`,
  one majorant lemma for all powers `u^k`); the general constant `LambdaDN K := sInf {c | RealRootedApprox (transform (heat c K))}`, upward-closed,
  bounded by Theorem 13 from any strip; `LambdaDN Φ = Λ'`, `≤ ⅛`, **`rh_iff_lambdaDN_Phi_nonpos`**. Newman–Wu 2020's `Λ_DN(ρ)` on the class. Pure trio.
* `RHClose.PolyaSpectralGap` and `RHClose.GoldenEighth` — the exact weighted
  Weil identity in probability language and its golden orbit-trace
  normalization over the whole level-prime family: every indexed copy of
  `T²+T−1` forces trace `−1`, so at fixed Hecke `q=2` the Chapter 5 Hashimoto
  orbit phase is `Tr²/(4q)=1/8`; `goldenFamilyGap_iff_rh` connects the
  all-level/all-copy inequality directly to the all-window Pólya gap and RH.
  This is the fixed-`q=2` anchor, not the moving `q -> p` wave. These are
  equivalences/reductions, not an unconditional proof of the gap.
  Pure trio.
* `RHClose.InvoluteQToP` — the two-index moving-wave mechanism: at every golden
  level `P`, `primeWaveSupport P` contains every prime `Q<=P`; the ordinary
  Hecke wave below `P` terminates in the involutive ramified operator `T_P`.
  `GoldenPrimeWaveFamily` retains every golden orbit copy and splits the full
  trace into photon + all golden copies + complementary cusp. Receipt 343's
  correctly shaped carrier is the linear Eichler Hecke Laplacian
  `wavePhotonEigenvalue P n * I - T n`: Ward row sums, nonnegative entries, and
  Eichler reciprocity prove its finite `1<=n<=P` von-Mangoldt energy
  nonnegative without Deligne. `fullWeightedPrimeEnergyTo` gives the matching
  literal arithmetic partial sums, and `goldenPolyaLevelResidual_tendsto`
  proves their cofinal golden-level limit. In
  `rh_of_golden_prime_wave_dirichletMatch` the golden orbit identity is
  explicitly rewritten to `1/8`; a vanishing linear-energy-to-residual
  discrepancy then gives `GoldenFamilyGap` and RH. The arithmetic family
  inhabitant and this norm-controlled graph-to-analytic transport remain
  explicit hypotheses, not proved facts. The older height-Gram/kernel-cutoff
  close remains for compatibility. Separately, receipt 335's doubled pencil
  gives the local-circle result.
  Pure trio.
* `RHClose.GoldenDiagonalPencil` — the golden minimal polynomial now supplies
  the diagonal as an operator, not merely as a scalar phase:
  `G = Bᵀ G B + G B`. Keeping the actual Hecke-2 coefficient
  `beta₂ = Λ(2)/sqrt(2)`, with the proved bound `beta₂ ≥ 1/4`, makes the
  beta-weighted Hecke-2 block pay the `1/8` diagonal; adding the remaining
  positive-semidefinite prime-power blocks preserves strict positivity. The
  module also connects fixed linear lifts and an independently fixed scale,
  through energy-matching and variance-norm limits, to
  `GoldenPrimeWaveDirichletMatch` and hence RH. Those two limits and the
  all-level arithmetic supplier remain hypotheses. The beta-weighted finite
  block theorem itself is proved. Pure trio.
* `RHClose.GoldenWindowAdapter` — constructs the finite `adapter_identity`
  from positive energy blocks and an admissible fixed scale, using the matrix
  square-root congruence in `GoldenEnergyAdapter`. `HeckeEnergyGram` derives
  the actual Hecke energy and Eichler norm matrices and their pullbacks.
  `ofEnergyBlocks` supplies the existing window-lift interface without an
  assumed adapter identity. The arithmetic family, positive block embeddings,
  unshifted window maps, and two analytic limits remain inputs. Pure trio.
* `RHClose.ToothResolvedCarrier` and `RHClose.GoldenPrimeToothWeight` — keep
  each prime-power tooth in a separate coordinate. The explicit trial
  `tau_(P,q^e)=16*kappa_(P,q^e)/q` turns supported spectral floors into the
  finite one-eighth gap. Support cannot be omitted because the photon is a
  zero mode. The trial is neither claimed unique nor canonical. Pure trio.
* `RHClose.ThetaDegeneracyTooth` — imports the finite consequence of the
  selected supersingular degeneracy-map identities into the current carrier:
  width/Petersson coordinates are converted exactly to reciprocal Eichler
  coordinates, and the odd adjoint branch squares to the Hecke tooth
  Laplacian. It types any future theta/Eichler--Selberg coefficient maps and
  their finite norm/energy sums. Actual coefficients, prime-power instances,
  comb/archimedean/pole unfolding, uniform bounds and two limits remain open.
  Pure trio.
* `RHClose.PressureToothEstimate` and `RHClose.PressurePseudoinverse` — turn the
  golden one-eighth tooth weights into a full finite form bound and construct
  the linear inverse-square-root/Moore--Penrose solve from an independent
  source. The energy is exactly the retained positive-mode source square, so
  shrinking positive floors cancel rather than requiring a uniform gap. Pure
  trio.
* `RHClose.PressureBesselSupplier` — formalizes both level-free automorphic
  coefficient orientations: the fixed-kernel output square-sum route and the
  direct orthonormal-family/operator-norm route. Its tower theorems allow all
  finite spectral data and the family to vary with the top level while keeping
  one external constant. A complex-Hilbert version feeds squared complex
  moduli directly into the real carrier. It proves both the fully normalized
  odd-edge Parseval identity and an all-prime-power canonical square-root
  source for the actual Hecke Laplacians. Its preferred finite-cutoff theorem
  proves the exact raw restricted-`L²` norm and first-slot integral bridges,
  then reduces the automorphic gap to pointwise matrix-coefficient realization
  and the uniform sum-of-convolved-output integrals furnished by the selected
  FLT theorem. Pure trio.
* `RHClose.CompleteWaveTraceStitch` — joins the complete Born/height Gram to
  the existing trace/Dirac carrier. Summing the coherent photon load over the
  reciprocal-Eichler coordinate basis is exactly the trace of the square of
  the single assembled Hecke operator, with every cross-tooth term retained.
  Coprime trace products reduce to ordinary Hecke traces by the tower's
  existing multiplicativity law. This removes a separate finite
  cross-packet Parseval premise while leaving the cofinal continuum
  identification explicit. Pure trio.
* `RHClose.GoldenHorizonTraceClose` — the single public assembly for the
  complete-wave route. It packages the two remaining cofinal second-moment
  identifications, applies the finite horizon-involution `1/8` inequality at
  every rung, passes the order through the two limits, obtains `SharpGap`, and
  invokes the existing exact `SharpGap ↔ RH` consumer. The final implication
  is pure trio; constructing those two second-moment limits remains open.
* `RHClose.GoldenHorizonCovarianceQuadrature` — reduces the compact
  two-endpoint horizon covariance exactly to the three radial moments of
  `rho`, `rho*f`, and `rho*f^2`, then applies the existing `Lambda(n)/n`
  quadrature to obtain the double-shell limit. This removes the need for an
  independent two-dimensional PNT; identifying the coherent Brandt trace
  square with this finite pair sum and removing the compact cutoff remain
  open. Pure trio.
* `RHClose.AnthropicFLTTraceAdapter` — incorporates the pinned Anthropic FLT
  cuspidal-basis, cut-trace, spectral-sum, and two-point projection architecture
  at the exact RHClose frontier. It separates the upstream packet expansion
  from the still-required Brandt-to-automorphic operator weld and the
  packet-to-horizon covariance identity. A levelwise weld plus the existing
  three-moment quadrature supplies the coherent-trace limit and converts to
  `GoldenHorizonSecondMomentLimits`; the actual arithmetic weld, compact-cutoff
  equality, and orientation-energy limit remain inputs. Pure trio.
* `RHClose.JacquetLanglandsAdelicLift` — upgrades the thesis's old
  prime-by-prime eigenvalue axiom to the exact simultaneous object required by
  the current proof: one invertible levelwise map intertwining every Hecke
  operator and preserving the reciprocal-Eichler/Petersson pairing. It proves
  conjugacy, complete-wave norm preservation, and equality of the complete
  squared traces. The positive Eichler weights now canonically construct this
  finite normalization and its inverse; the arithmetic content is narrowed to
  identifying the conjugated matrices with the actual automorphic convolution
  operators. Detailed balance and the tower's all-index commutation now also
  prove a complete internal orthogonal direct sum of joint Hecke eigenspaces,
  so simultaneous finite diagonalization is no longer an input.
  `RHClose.PhotonWardCentering` then uses the already-present
  `T₁ = I` tooth to change only the identity coefficient, proves the complete
  coherent Ward moment is exactly zero, and proves the centered operator kills
  the photon vector. The centered JL/FLT adapter therefore derives photon
  cancellation instead of accepting it as an independent field. Constructing
  The preferred missing arithmetic theorem is the classical
  Jacquet--Langlands construction of an adelic cusp function from every
  non-photon Brandt packet; the retained Anthropic direct consumer then gives
  exact genuine cusp realization. Its multiplicity/completeness, the
  automorphic operator identification, and the remaining cuspidal trace with
  the FLT cut trace remain inputs, now isolated as
  `CanonicalCenteredCutTraceMatch`. Pure trio.
* `RHClose.CanonicalHeckePacketTrace` — applies the finite spectral theorem to
  the canonically normalized complete Hecke operator. The coherent trace
  square is exactly the sum, with multiplicity, of nonnegative squared packet
  eigenvalues. This canonically supplies both the abstract packet expansion
  and the finite Brandt/cut-trace weld; only equality of that explicit packet
  sum with the horizon covariance remains. It also proves that the old
  orientation-energy limit follows from the coherent-trace limit plus a
  vanishing discrepancy between the exact mirror remainder and the already
  proved level-aligned Pólya residual. Crucially, the unsplit parallelogram
  identity also proves that this complete two-orientation architecture forces
  the stronger finite coefficient `1/2`; hence its two proposed limits imply
  a universal half-gap, not merely the desired `1/8`. This is a structural
  warning against identifying the intermediate coherent trace directly with
  full Pólya variance. Twelve selected declarations are pure trio.
* `RHClose.CanonicalWickTrace` and `RHClose.WickCovariance` — recast the
  complete arbitrary-level Hecke wave and the compact horizon covariance in
  one complex-time language. The second derivative at the Wick point is
  exactly the complete squared Hecke trace, retaining every cross-prime term;
  the shell covariance is exactly the curvature numerator
  `Z(0) * Z''(0) - Z'(0)^2`. Thus the formerly monolithic packet/covariance
  weld separates into zeroth-mass normalization, first Ward/Galois moment,
  and second trace-moment matching along the golden cascade. The modules do
  not assert those arithmetic matches or their cofinal limits. Sixteen selected
  declarations across the raw and evenized flatness/curvature packages are
  pure trio.
* `RHClose.ThreeColorHalfClose` — corrects that continuum normalization by
  retaining the valid one-reflection `1/2` inequality as the third of three
  color halvings. The first two color quotients make the intermediate coherent
  trace tend to one quarter of full variance, so the final mirror half gives
  `1/8`. Lean proves `(1/2)^3 = 1/8` is simultaneously the spherical-octant
  fraction and the golden `q=2` phase. `OctantUniformQuotient` moreover
  realizes the product as three nested Boolean half-averages on arbitrary
  finite face waves. A conditional consumer reaches the sharp Pólya gap and
  RH. Transporting those averages through the concrete Brandt/Hecke
  intertwiner remains open; Deligne alone does not construct that transport.
  Seven selected declarations are pure trio.
* `RHClose.FaceBrandtMetric167` — performs that transport at the concrete base
  level. It encodes receipt 198's actual columns `δ₄−δ₆` and `δ₇−δ₈`,
  checks their action under the literal `B₂(167)`, and composes them with the
  existing triangular octant frame. The resulting `15×2` map both pulls the
  reciprocal Eichler metric back to the exact `A₂` Gram and intertwines the
  metric-covariant golden generator. Extending this construction coherently
  through all golden levels and the cofinal Pólya limit remains open. Six
  selected declarations are pure trio.
* `RHClose.GoldenMetricTraceTransport` — extracts the exact trace consequence
  of a metric-corrected golden packet. If `EᵀDE=G` and `BE=EA`, the metric
  left inverse recovers `A`; after the full finite Hecke sum is assembled and
  squared, its compressed ambient trace is exactly the intrinsic golden
  packet-square trace. The tower wrapper ranges over the selected golden
  level primes only. Its moving-wave specialization retains all and only the
  Hecke primes `Q ≤ P`; the general finite-support result also admits the
  prime-power teeth. A dependent orbit index retains every golden copy with
  multiplicity and records pairwise metric orthogonality. Constructing that
  packet family at every cofinal golden prime and proving its two color-moment
  limits remain open. Eleven selected
  declarations are pure trio.
* RHClose.GoldenFrickeScaleReflection — proves that Fricke is exact reflection
  of logarithmic scale and, more sharply, constructs the Cayley projection
  p_N(s)=i(1+s)/(sqrt(N)(1-s)) of the signed-height cell range. The centered
  disk coordinate recovers s, sheet reflection s -> -s intertwines exactly
  with tau -> -1/(N*tau), and s=tanh(u/2) recovers the horizon-mirror scale.
  This is the finite-cell commuting square; it does not construct a sphere
  eversion or the global Kerr/Hecke realization. Pure trio.
* `RHClose.BanachResidualClosure` — replaces the final raw graph-to-Pólya
  discrepancy limit by a uniform Banach condition on that exact discrepancy.
  A nonnegative contraction constant `κ < 1` at every successive golden rung
  forces the residual to zero and feeds the existing residual-match theorem,
  yielding RH. The literal fixed-map variant asks for a strict contraction
  `T : ℝ → ℝ`, proves zero is its fixed point, and identifies successive
  finite discrepancies with its iterates. Constructing that actual
  level-transition map and its contraction estimate remains the analytic
  supplier. Pure trio.
* `RHClose.Drive` — the pieces currently being driven (2026-09-02/03 S-series): the
  zero-side form, the width induction, the ground energy, the band, the φ⁴ scalar,
  Pólya's Φ and its transform, Lee–Yang and its bridge, the theta chain, pair correlation.

Rules of the base (2026-09-03, Tom): only what is on the drive lives here; new work is a
new file under `RHClose/`; nothing outside `RHClose/` is edited from here; a route is never
labelled dead — it is imported when it is needed.

Build only the module being changed, e.g. `LEAN_NUM_THREADS=2 lake build --old RHClose.BudgetReduction`
(single lane). Use selected axiom prints; a full Gate run is separate and only on request.
-/
