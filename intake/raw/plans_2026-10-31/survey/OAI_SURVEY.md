# Survey of the OpenAI-bridge Lean (intake/raw/openai_bridge/lean/OAI) for what helps the RH proof here

Date 2026-10-31. Read-only survey; no builds, no git. Method: every `.lean` file under `OAI/Thesis/RHProof` (29), `OAI/Thesis/ClassicalRH` (13)
and `OAI/Bridge` (970) was scanned by a comment- and string-stripping script for code-level `sorry`, `axiom`, `opaque`, `native_decide`,
`admit`, `unsafe`, `implemented_by`, `extern`, `partial def` (docstrings that say "PROVEN" were not trusted). The 29 RHProof modules and
the candidate Bridge modules were then read. Nothing was compiled: "hole-free" below means "no code-level hole in the source", not "rebuilt".
Intake note: the intake copy of `OAI/Bridge` has 140 top-level modules; the live checkout has 141 (`WilsonPencil.lean` is missing from intake, unit 7
ported it from `openai-math/lean @ d95f025cd`).

## 0. Bottom line
* The RHProof chain (29 modules) contains nothing to port. Its three "routes" to Mathlib's `RiemannHypothesis` close only through assumed
  bridges (`theorem_R`, `theorem_P`, `LemmaL : Prop`, `weil_is_lee_yang_partition_holds`, ...). Several of its axioms are inconsistent as stated
  (it proves `False`), so `#print axioms` on its RH theorems is vacuous, not just conditional (section 1.3).
* OAI/Bridge is a large body of hole-free but mostly conditional Lean. Its unconditional content is (a) a zero-free region, which lives in
  OpenAI's trunk outside the intake (section 3), and (b) finite-level / archimedean identities, most of which the repo has already ported through
  `brandt_bridge`. A short list of hole-free, not-yet-ported, relevant declarations is in section 4 (PORT).
* No positivity certificate for the Eisenstein/zeta piece, and no hypothesis weaker than RH that is not already in the repo, except the trunk's
  unconditional `zeta != 0` on `Re s > 41999/48000` (not in intake; section 3).

## 1. OAI/Thesis/RHProof (29 modules)

### 1.1 Table (holes = code-level, comments stripped; line numbers are in the file)

| module | what it proves | holes | claimed link to RH | verdict |
|---|---|---|---|---|
| Main | Re-exports; `zero_free_half` (= Mathlib `riemannZeta_ne_zero_of_one_le_re`), `symmetry`, three `rh_via_*` conditional theorems, `riemann_hypothesis`, `riemann_hypothesis_via_gram` | `axiom weil_is_lee_yang_partition_holds` Main:158 | `riemann_hypothesis := rh_via_lee_yang_schur weil_is_lee_yang_partition_holds`: the only content is the assumed `Prop` | SKIP. `riemann_hypothesis_via_gram` is circular (`ccmMu_nonneg_at_gram` is derived from `QuartetForcing.quartet_forcing_yields_rh`, i.e. from RH) and rests on an inconsistent axiom |
| WeilReduction | `rh_of_lemmaL : LemmaL -> RiemannHypothesis` by `theorem_R.mp (theorem_P h)`; `rh_of_lemmaL_skeleton` (pure logic) | `axiom WeilPositivity : Prop` :49, `axiom LemmaL : Prop` :55, `axiom theorem_R` :59, `axiom theorem_P` :65 | all links assumed (opaque Props) | SKIP |
| Transport | `positivity_at_integer_q` (linarith algebra), `positivity_closed = isClosed_Ici`, `indicial_on_line` | `axiom throat_identification : Prop` :54, `axiom transport_yields_lemmaL` :59 | assumed | SKIP |
| LPBridge | `rh_via_lp` | `axiom CKMRVd32 : Prop` :31, `axiom lp_yields_lemmaL` :37 | assumed; "CKMRV at d=32" is not known to exist | SKIP |
| SchurClosure | `schur_nonneg_of_norm_le`, `norm_le_of_schur_nonneg`, `lee_yang_is_schur`, `eichler_to_schur`, `full_closure`, `rank_one_frobenius_factorizes`, `rank_one_cross_identity` (all real, all elementary) | `axiom weil_is_lee_yang_partition : Prop` :207, `axiom schur_closure_yields_lemmaL` :214 | assumed seam. (Bridge `WeilParity.weil_lee_yang_partition` later shows the parity partition has odd part h = 0, so the "Lee-Yang" content is trivial) | SKIP |
| LeeYangProof | self-inversive exclusion (`no_zeros_outside_of_no_zeros_inside` :42, `zeros_on_unit_circle` :64), Blaschke identity/bound (`blaschke_identity` :164, `blaschke_norm_le` :174), `lee_yang_two_spins` :214, 3- and 4-spin real cases. `lee_yang_full_statement` :569 is only the 2-variable engine `g + w h != 0`; no n-spin theorem | none | the "full Lee-Yang" docstring claims are not backed: only n <= 2 (and product cases) are proved | SKIP (blaschke and the engine are already in the repo, 3 files each) |
| LeeYang | single-site base case | `axiom lee_yang_circle_theorem` :97 (n-spin statement) | **false as stated**: the sum multiplies A_ij over pairs *inside* S (`S.offDiag.filter (p.1<p.2)`), not across S x S^c. n = 2, A01 = A10 = -1, z0 = -1/2, z1 = -1/3: 1 + z0 + z1 + A01 z0 z1 = 1 - 1/2 - 1/3 - 1/6 = 0 with all |z| < 1 (checked in exact rationals). Bridge `ThesisAxiomCheck` independently reports it inconsistent at n = 3. Unused downstream | SKIP |
| GraphRH | discriminant algebra: `ihara_discriminant_nonpos`, `mass_gap`, `eisenstein_discriminant` | `axiom deligne_bound (q) (hq) (lam) (hcusp : True) : lam^2 <= 4*q` :26 (proves False: q=1, lam=3), `axiom ihara_roots_verified : True` :50, `axiom lee_yang_verified : True` :55 | Deligne as an axiom over all reals | SKIP (repo has the correct per-level version via Deligne on the cusp space: `Bridge.GraphRH.level_graphRH`) |
| GramPoints | Gram point definitions and elementary bounds | `axiom gramPoint_exists_unique` :61 | **inconsistent**: `riemannSiegelTheta` uses principal `Complex.arg` (<= pi), so for t > 2 pi, theta(t) < pi - pi log pi < 0 and no t with theta(t) = pi exists (`Bridge.ThesisAxiomCheck.gramPoint_axiom_inconsistent`). Everything that uses `gramPoint` is vacuous | SKIP |
| CCMDiscretization | `rh_iff_ccmMu_nonneg_at_gram` (pure order theory over `ccmMu`) | `axiom ccmMu` :91, `axiom ccmMu_eq_prolate` :106, `axiom gramPoint_tendsto_atTop` :217 | opaque real `ccmMu`; assumed antitone, limit 0, and `ccmPincer` | SKIP |
| Prolate | structure of the CCM operator as opaque `Type`s | `axiom prolate_symmetric/semibounded/friedrichs... : forall l, True` (:113, :123, :131: placeholders), `axiom prolate_trace_nonneg : forall l, 0 <= prolateMinPositiveEigenvalue l` :154, `axiom prolate_rh_iff_min_nonneg` :214, antitone :176, tendsto :188, metaplectic placeholder :239 | `prolate_trace_nonneg` + `prolate_rh_iff_min_nonneg` already give `RiemannHypothesis` outright (`Sonin.lemma_l_archimedean_closure`): RH is assumed twice over | SKIP |
| Sonin | `PlaceSet`, `SoninSemilocal`, `DeBrangesSpace` as opaque `Type`s; stability and de Branges isomorphism as `True` | axioms :92-:150 | citation of CCM 2024 Thm 4.6 / Prop 4.8, no content | SKIP |
| Metaplectic | all `Type`/`True` axioms (:106-:385) | 15+ axioms, no theorem | prose | SKIP |
| QuartetForcing | five opaque receipts and a rule | `Receipt198A/E/200/201/205 : Prop` + `_holds` axioms :90-:146, `quartet_forcing_rule` :162 : (receipts) -> RiemannHypothesis | RH is an axiom with five decoy premises | SKIP |
| CKMRV | sphere-packing stand-ins | 7 `opaque`, 6 `sorry` (:124-:172, "re-exports"), `axiom ckmrv_d32 : True` :191 | none | SKIP |
| CKMRV32 | `dim_M16 = 2` re-export; `bw32_density_from_factors : True`; a note that the tensor product does not satisfy the LP sign condition | none | none (the file itself says the d=32 construction is open) | SKIP |
| BW32Rootless | `dim_M16 : rank M_16(Gamma 1) = 2` (real, via Mathlib `ModularForm.dimension_level_one`) | `axiom bw32_rootless : True` :78, `native_decide` at :137, :138 (Prime 3617, Prime 691) | rootlessness only "attested" | SKIP (dim M_16 = 2 is a one-liner from Mathlib; everything else is `decide` on numerals) |
| MagicFunction32 | Mathlib-port of E4 normalisation facts (`E4_const`, `E4_linear = 240`, `Delta_linear`, `dim_M4_one`, `cusp_16_iso_mod_4`) | none | none (no magic function is constructed) | SKIP: all are Mathlib lemmas restated |
| Connes | Euler-product / zero-free restatements of Mathlib | `axiom euler_product_formalized : True` :85, `function_field_positivity_formalized : True` :108, `connes_thm4_critical_strip : True` :114, `connes_thm5 : True` :120 | none | SKIP |
| OS3, EulerProduct, FunctionalEquation, ZeroFreeRegion | one-line re-exports of Mathlib (`vonMangoldt_nonneg`, `riemannZeta_eulerProduct`, `completedRiemannZeta_one_sub`, `riemannZeta_ne_zero_of_one_le_re`, `psi_nonneg`, ...). `zero_free_region_summary : True := trivial` | none | the "proven chain" is Mathlib | SKIP |
| Pincer, SumOfSquares | `le_ciInf`, `ge_of_tendsto`, `sq_nonneg` restated | none | none | SKIP |
| Substrate, GoldenEigenform, LogDictionary | arithmetic by `decide`; golden-ratio identities from Mathlib; `hasSum_mellin` restated; `explicit_formula_is_poisson : True` | none (the `True`s are theorems, vacuous) | none | SKIP |
| ThroatMeasure | defs `gammaArg`, `throatMeasure = normSq Gamma(1/4 + it/2)`, `riemannSiegelTheta` (principal arg: wrong branch), `throatMeasure_pos_iff` | none | none | SKIP as written (the defs are used by Bridge `ArchimedeanJoin`; see section 4) |

Inventory of the 29: BW32Rootless, CCMDiscretization, CKMRV, CKMRV32, Connes, EulerProduct, FunctionalEquation, GoldenEigenform, GramPoints, GraphRH,
LPBridge, LeeYang, LeeYangProof, LogDictionary, MagicFunction32, Main, Metaplectic, OS3, Pincer, Prolate, QuartetForcing, SchurClosure, Sonin,
Substrate, SumOfSquares, ThroatMeasure, Transport, WeilReduction, ZeroFreeRegion. All SKIP. Hole count matches the intake hole map (RHProof:
the only RH-closing axiom is Main:158), but this survey adds: the `: True`/opaque-`Prop` axioms (about 40) and the three inconsistent axioms below.

### 1.2 What is genuinely true and non-trivial in RHProof
Only `SchurClosure.rank_one_frobenius_factorizes` / `rank_one_cross_identity` (Frobenius norm of an outer product is the product of norms; no
RH content), `LeeYangProof.blaschke_identity` / `blaschke_norm_le` / `lee_yang_two_spins` (2-spin Lee-Yang, already in the repo) and
`BW32Rootless.dim_M16`. Nothing touches Weil positivity, the explicit formula, prolate spaces, Cohn-Elkies, or the Gamma factor beyond definitions.

### 1.3 Inconsistent axioms (the chain proves False)
1. `GraphRH.deligne_bound` :26 (`hcusp : True`): `deligne_bound 1 one_pos 3 trivial : 9 <= 4`. Proved in `Bridge.ThesisAxiomCheck.deligne_bound_inconsistent`.
2. `GramPoints.gramPoint_exists_unique` :61 (wrong branch of arg). Proved in `ThesisAxiomCheck.gramPoint_axiom_inconsistent`.
3. `LeeYang.lee_yang_circle_theorem` :97 (wrong partition function; counterexample above). Not proved False in Lean by OAI; checked here by hand.
Consequence: `#print axioms RHProof.Main.riemann_hypothesis` is not evidence of anything. The repo already treats the Lee-Yang door as unsatisfiable
(LIVE_PROOF unit 5 note) so this changes no plan.

### 1.4 Sphere packing / Cohn-Elkies / magic functions / theta series
Not present as mathematics. `CKMRV` declares `SpherePackingConstant` etc. as `opaque` and its re-exports are `sorry`. `CKMRV32` and
`BW32Rootless` state in their own docstrings that the tensor-product sign condition fails and the d=32 interpolation basis is open. No Bridge
module mentions E8, Leech, Cohn-Elkies or lattice theta series (grep over 970 files). The d = 32 claim also contradicts the literature
(the Cohn-Elkies LP bound is not known to be sharp at d = 32; an LP-tight function there would prove BW32/unimodular-32 optimality). Verdict: nothing for items on the lattice list.

## 2. OAI/Thesis/ClassicalRH (13 modules; outside the requested scope, checked for completeness)
`PerLevel`, `BrandtData`, and `Confluence/{CloseTarget, DegreeForm, DenseInvariance, EMap, EichlerMetric, HurwitzMembership, InvarianceProposition,
PoleParity, StabilityTheorem, Transport}`. Only hole: `Confluence/StabilityTheorem.lean:121 axiom weil_criterion_windows` (the repo has it proved:
`RH.Thesis.weil_criterion_windows_proved`). All are subsets of `intake/raw/thesis_rh/lean_rh_final/ClassicalRH` (same names), so they are covered by
the intake hole map. Two small items that are not in `Solutions/`/`Theorems/` and are hole-free:
* `Confluence/CloseTarget.lean:76 psd_of_one_line_payment`: A Hermitian with negative set a single line R d, plus c >= 0 with
  0 <= d^T A d + c (d^T d)^2, gives (A + c d d^T) PosSemidef. Exact "photon pays the one ghost" lemma. (Copy at `Bridge/PaymentPhoton.lean`.)
* `Confluence/DenseInvariance.lean:117 log_primes_dense` (subgroup generated by log 2, log 3 is dense). Elementary; not an RH step.
Verdict: MAYBE (tiny), see section 4.

## 3. OpenAI's trunk (outside the intake, found while tracing sockets)
`/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean` states
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re : 41999/48000 < s.re -> riemannZeta s != 0` (and the Dirichlet L-function version). My code-level
scan of all 2,926 `DirichletL` files finds no `sorry`/`axiom`. This is the one result in the OpenAI material that is both unconditional and not in
Mathlib or the repo, and it is a strictly weaker open statement than our leaf: it reduces `zeta_ne_zero_of_half_lt_re` to the strip
`1/2 < Re s <= 41999/48000`. Costs, so Tom can weigh it: toolchain v4.34.1 vs our v4.33.1; about 3.0M lines under `OAI/NumberTheory`;
external imports `PrimeNumberTheoremAnd.*`, `StrongPNT.*`, `RellichKondrachov.*`; the repo's rule that statements are frozen (a replan with a new
`Thm_` stub `zeta_ne_zero_of_gt_41999_48000` and a derived leaf would be a Gate A item). The LIVE_PROOF note says the Bridge does not constrain
the trunk. Whether any of our doors can use a strip-only hypothesis is not known from this survey. (The only consumer in Bridge,
`DeBruijnLadder.zeros_near_line` :50: every nontrivial zero has |Re rho - 1/2| <= 3/8, hence Lambda <= 9/128; needs the trunk.)
Verdict: MAYBE-heavy (decision for Tom; I did not read the trunk's proof, only its statement and imports).

## 4. OAI/Bridge (970 files)

### 4.1 Hole census (code-level)
* 43 `sorry`, 1 `axiom` over all of `Bridge/` plus `Thesis/ClassicalRH`.
* Top-level modules with a code-level hole: SymmetricLevels:133, JacobiTower:69, PhotonRenorm:227, PhotonSector:134, PhotonSignal:232,
  LowPhotonFinal:46, TowerProbe:171, PhotonProbe:506/:521, QuadraticSwing:80/:85/:91, LowPhotonTime:269, BrandtProbe:162/:171.
  (The repo ported PhotonRenorm, PhotonSector, SymmetricLevels, BrandtProbe via `brandt_bridge`, keeping only the hole-free parts.)
* Subtrees: `HalfChain` 202 files / 15 holes; `DescentA` 202 / 4; `DescentB` 202 / 7; `PhotonHigh` 157 / 1 (`LowPhotonTime.lean:86`, the named photon-split leaf);
  `HalfLinesEnergy` 59 / 0; `BrandtProbe` 14 / 0.
* The other ~140 top-level modules are hole-free at code level; many `sorry` words in headers are in comments.
* Import-closure check: 116 of the 135 top-level modules import (transitively) OpenAI's `OAI.NumberTheory` trunk; the 18 that do not: ArchimedeanJoin (thesis defs),
  ArgumentPrinciple, BowenLanford (WilsonPencil), Ceiling, DualCancel, FieldWall, Front, GoldenPhase, GramPhotonSplit, HalfRepair, LongDualObstruction,
  PaymentPhoton, ScatteringChannel, TeethContour, TeethFit, ThesisAxiomCheck, Throat, WeilParity. Corner needs the external `TauCeti` (Vitali).
  Trunk reach by import does not preclude porting (unit 7 used the `gen.py` oai source kind to pull only the needed declarations), only the sub-closure that is used matters.

### 4.2 Already in the repo (Solutions/ or Theorems/), no action
ArgumentPrinciple (37 files), BrandtProbe, BrandtTower (incl. the PontryaginPencil items `pen_noNegPlane`, `le_one_negEigen_of_noNegPlane`, ...), CMStrip (+StripLevel,
171), CMWindow, DualCancel, FreeItems, GraphRH, HilbertPolya, Hurwitz (`hurwitz_ne_zero`), KreinLanger, LeeYangPrimes, LocalWeil, PencilGaps, PhotonRenorm,
PhotonSector, ScatteringChannel, SymmetricLevels, WeilParity (80), WilsonPencil. Not re-surveyed.

### 4.3 Module verdicts (the 140 + subtrees, grouped)

PORT (hole-free, relevant, not in repo; the repo's LIVE_PROOF row 5 already lists Throat, ArchimedeanJoin, Discharged as "port pending"):
| declarations | file:line | why |
|---|---|---|
| `dilate_pairing` :45, `throat_pair` :78 (`<U_a xi, U_b xi> = 1/sqrt(cosh(a-b))`), `throat` :92, `xi_normalized`, `throat_posDef` :104 (sum_ij c_i c_j / sqrt(cosh(x_i - x_j)) >= 0, the CCM/Connes archimedean autocorrelation is positive-definite = Lemma A's Fourier side) | Bridge/Throat.lean | Throat/Gamma-factor. Mathlib-only imports (`integral_gaussian`), 126 lines, no hole; not in Mathlib. A genuine positive-definiteness proof for the archimedean kernel, but it is the Fourier side of the *throat measure* and is unconditionally true; it does not carry Weil positivity of the whole form |
| `gammaArg_polar`, `gammaArg_ne_zero`, `riemannSiegelTheta_hasDerivAt` :75 (on the slit plane), `archWeight_eq` :103 (`archWeight r = 2 phaseVelocity r + log pi`), `archTerm_eq_phase`, `weil_eq_phase` :129 | Bridge/ArchimedeanJoin.lean | the Weil archimedean term as the Riemann-Siegel phase velocity. Needs the RHProof defs `gammaArg`/`riemannSiegelTheta` (principal-arg branch; harmless for the local derivative statement, not for Gram points) and `WeilParity.archWeight`. Overlaps the repo's `DigammaSeries` (13) and `WeilParity` (80) — check before generating |
| `mellin_dilate` :42 (M(U_x f)(s) = e^{x(1/2 - s)} M f(s)), `norm_dilate_factor`, `norm_dilate_factor_half` (unitary exactly on Re s = 1/2), `mellin_heat` :80 (Mellin of e^{-t/X} is X^s Gamma(s)), `heat_eq_dilate` | Bridge/Archimedean.lean | critical line as the unitarity locus of the dilation flow. Only the first five use Mathlib alone; `level_F_eq_mellin` :121 needs `PhotonLevel` |
| `psd_of_one_line_payment` | Thesis/ClassicalRH/Confluence/CloseTarget.lean:76 (copy Bridge/PaymentPhoton.lean) | photon-as-one-ghost payment lemma, exact and unconditional; pairs with `PontryaginPencil` already in repo |
| `inner_eq_photon_add_cusp` :69, `norm_sq_cusp` :76, `photon_energy_le` :92 | Bridge/GramPhotonSplit.lean | exact `<A,B> = photon + cusp` for an orthonormal photon family; the repo has the Brandt-specific `trace_mul_eq_photon_add_complement` (2 files) but not this general form. Elementary |

MAYBE:
| idea | files | what it needs |
|---|---|---|
| Ward-Grassmann door: RH iff local boundedness of `R_n(s) = prod_{p<n}(1-p^{-s}) exp(K_{log n}(s))` on Re s > 1/2 (`riemannHypothesis_of_wardBounded`, `wardConvergence_iff_bounded`); also `frullani` (wardLimit s = -log(s-1)), `tendsto_wardCounter`, `tendsto_wardProduct`, `Z_differentiable`, finite stages zero-free on Re s > 0 (`wardProduct_ne_zero`) | WardGrassmann.lean:229/:284/:325, Corner.lean:120/:124 | It is an alternative form of the repo's `DeepRH` door (prime-sum / Euler-product convergence on Re s > 1/2), not weaker; `WardBounded` is RH-strength. Corner needs `TauCeti` Vitali (the repo's DeepRH already has a locally uniform convergence argument: `S_RH_DeepRH_tail_tendstoLocallyUniformlyOn`). Cheap to port only the unconditional Frullani/counterterm lemmas; the Mathlib `Frullani.integral_Ioi_eq` may shorten them |
| `pencil_det` :70 (`det((1+2t^2)I - tB) = prod over eigenvalues`), `cusp_det_ne_zero` :110, `trace_pow_eq_sum_orbits`, `not_tower_of_periodic` :237 (no 2-periodic function equals the photon target) | BowenLanford.lean | general linear algebra over `Matrix.charpoly.roots`, plus a negative result. Needs WilsonPencil (in repo). Low value: local at the prime 2 |
| Meixner-Pollaczek Jacobi matrix of the throat measure (`jacobi_throat` :66, open `sorry`) | JacobiTower.lean | classical Gauss quadrature statement tying `Throat` to the CCM Jacobi picture; no RH consequence; would need orthogonal polynomials for the weight |Gamma(1/4 + is/2)|^2 |
| Collective moment: `Lambda_b(1/2+y+ix)`'s double Mellin in the dilation `j` gives `|Lambda_b|^2` (`double_mellin` :293, `collective_moment` :436, `riemannHypothesis_of_collective` :466) | PhotonCollective.lean | an RH-equivalent reformulation for `L(eta0) = zeta * L(chi_-3)` (Dedekind zeta of Q(omega)), stronger than RH for zeta; a Mellin-Parseval identity, no positivity of the moment is proved. Needs PhotonLevelCM/PhotonTargetEta0 (trunk reach) |
| `log_primes_dense` | ClassicalRH/Confluence/DenseInvariance.lean:117 | elementary, not on a path |
| OpenAI trunk 7/8 theorem | section 3 | Tom's decision; heavy |

SKIP (reasons):
* Wiring of OpenAI's probe/contract at other boundaries: HalfChain, DescentA, DescentB, PhotonHigh, HalfLinesEnergy (generated copies of the trunk at theta = 1/2, 36002/48000,
  30001/48000, 41500/48000), HalfFill, HalfRange, HalfConnect, HalfLines*, Socket, ForceHalf, ProbeOnly, TailOpenAI, TailEventually, EulerClauseTheta, EulerHalf, HalfEuler, HalfEulerWalls, MarginWalls,
  MotiveEuler/Spine/Hecke/Growth/Local, LowPhoton*, LowGramTwoTime*, ContractProbe/High/Spine, ProbeBraid, JoinUp, PrincipalPhoton, PhotonPrincipalSplit, CrossBlockPhoton, CubicSieveTransport,
  DescentB* : all depend on the trunk's internal objects (rows, sextic Gauss sums, Gram scales) and either keep named `sorry` leaves at theta < 7/8 or are refutations of those leaves. LIVE_PROOF records that
  the HalfChain's six Euler leaves are *false as stated* (`HalfEulerWalls`), that OpenAI's slot replacement fails below 3/5 (GRH-strength), and the probe tops out at theta* ~ 0.875.
  The one sorry leaf on the photon-geometry theorem (zeta != 0 for Re s > 41500/48000), `LowPhotonTime.photon_time_split` (PhotonHigh/Bridge/LowPhotonTime.lean:86), is not a reduction that helps ours.
* Parameter LPs and walls specific to OpenAI's architecture: Ceiling, FieldWall, FifthFrequency, EndpointTheta, Boundary0874, Constant232, GoldenEndpoint, GeneralRowNorm, LongDualObstruction, TeethFit, TeethContour, SplitWall, QuadraticSwing (4 sorry),
  PhotonGainTest, PhotonGeometry, HalfRepair, LowContour, Chirality. (Negative results; already in LIVE_PROOF section 8.)
* Photon levels toward `L(eta0)` / `zeta*L(chi_-3)`: PhotonLevel*, PhotonCollective (above), PhotonContinuation, PhotonFrontAny, PhotonLightUp, PhotonLevelCM, PhotonTargetEta0, PhotonWallBox, PhotonSignal (1 sorry),
  PhotonProbe (2), PhotonProbeLow, PhotonLevelsRH, PoleCheck, LevelTower, RHTie, ConnectPhoton, Front, FrontStrip, StrongFront, StrongFrontExp, TowerProbe (1), Discharged (all conditional on `PhotonWall`/`KappaOne`/`TailSubordinate`). The terminal theorem
  `KappaRH.riemannHypothesis_of_kappaOne` :296 has hypothesis `forall k, KappaOne P k` (open; LIVE_PROOF records link 5 NEG: the level's Weil form has 2-4 negative squares).
* Finite-level / pencil / Krein-Langer / CM-window material: already in the repo (4.2) or its leftovers (CMLevels, CMShift, CMTower, CMStripLevel, VisibleZeros, PontryaginPencil, KappaRH, PhotonLevelExplicit): conditional on open inputs listed in LIVE_PROOF.
* DeBruijnLadder, Chirality, MotiveHecke etc.: need the trunk.
* ThesisAxiomCheck: useful as a record (section 1.3), not a port.

## 5. The question: a positivity certificate for the Eisenstein / zeta piece, or a hypothesis weaker than RH?
**No positivity certificate.** The only Eisenstein-sector statement proved without hypotheses is structural: the Eichler metric makes the photon the single
indefinite direction of the pencil form (`pen ℓ`), the pencil form has at most one negative square, and a rank-one payment covers it (`psd_of_one_line_payment`);
the repo already has the first two. The payment is only conditional: `photon_time_split` (PhotonHigh/Bridge/LowPhotonTime.lean:86, the one sorry on the photon-geometry theorem) is open, and the level's Weil form has 2-4 negative squares (LIVE_PROOF link 5), so no certificate is produced. `WeilParity.weil_lee_yang_partition`
shows the thesis's Lee-Yang "ferromagnetic partition" has odd part h = 0 identically, i.e. the Lee-Yang mechanism gives nothing; `PhotonCollective` gives
the identity `integral C_j(1+2ix) j^{y-1} dj = |Lambda_b(1/2+y+ix)|^2` but no sign statement on `C_j`. `Throat.throat_posDef` is a true positive-definiteness
statement, for the throat kernel only. **No hypothesis weaker than RH** is found in `RHProof` (all its premises are RH in other words, or inconsistent), and none in
`Bridge` beyond what the repo already has (the Ward-Grassmann boundedness and the collective-moment condition are RH-equivalent restatements). **One exception:
the unconditional strip result `zeta != 0` for `Re s > 41999/48000`** in OpenAI's trunk (section 3), which is not in the intake, is hole-free by my scan,
and would shrink the open statement to `1/2 < Re s <= 41999/48000`; whether a door can exploit that is not settled here.

## 6. Method caveats
* Hole detection is textual (comments/strings stripped). Not compiled; `#print axioms` lines in the sources are not Lean outputs I ran.
* Mathlib/repo duplication was checked with `lean_local_search` (index still "warming") and grep over `Theorems/ Solutions/ Definitions/ ForMathlib/`; declaration-level duplicates inside generated Solutions
  with different names are possible.
* I did not read bodies of the 800+ files in the generated subtrees; verdicts there come from the headers, `LIVE_PROOF.md` (frozen copy at 2026-10-25) and hole counts.
