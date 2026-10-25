# RHClose full declaration-level stitch audit — 2026-09-13

## Bottom line

The current umbrella-plus-frontier `RHClose` environment contains **4,044 declarations**,
**14,014 proof/body dependency edges**, **10,458 type dependency edges**, and
**59 theorems whose types directly mention `RiemannHypothesis`**. Only 633
declarations occur in the proof/body closure of at least one of those terminal
theorems; 3,411 do not. These counts come from Lean's elaborated environment,
not from source-name or import-text matching. This is a complete dump of that
elaborated environment, but it is not a claim that every unimported `.lean`
file in the directory is present. The later source sweep below found
`CanonicalPressureLift` outside the umbrella imports.

The current three-color theorem is not the assembled repository close. Its
proof closure has 174 declarations across 28 modules, but contains **zero**
declarations from each of the following current finite-construction modules:

- `OctantUniformQuotient`, `OctantMatchingEnergy`,
  `OctantCompleteWaveStitch`, and `OctantGoldenMetricStitch`;
- `FaceBrandtMetric167`, `GoldenMetricTraceTransport`, and
  `SignedMetricCovariantGolden`;
- `JacquetLanglandsAdelicLift`, `CanonicalWickTrace`, and `WickCovariance`;
- `GlobalPeterssonLift`, `ThetaDegeneracyTooth`,
  `PressurePseudoinverse`, and `PressureBesselSupplier`.

That is why following only `ThreeColorHalfClose` made the project look much
smaller and more repetitive than it is.

## Reproducible artifacts

- `scripts/all_rhclose_deps.lean` enumerates every elaborated declaration and
  separates proof/body dependencies from type dependencies.
- `verification/September13AllRHCloseDependencies.tsv` is the raw Lean dump.
- `RHCLOSE_DECLARATION_GRAPH_2026-09-13.json` contains the complete inventory,
  exact edge lists, all detected RH terminals, and their proof closures.
- `RHCLOSE_DECLARATION_GRAPH_2026-09-13_all.dot` and `.svg` contain the full
  4,044-declaration graph. No declaration is removed.
- `RHCLOSE_DECLARATION_GRAPH_2026-09-13_rh_terminal_cone.dot` and `.svg` are
  derived views containing the RH-terminal cones. They are filters of the
  complete graph, not reduced source corpora.

The first audit attempt exposed a stale-root hazard: `RHClose.olean` was built
at 00:51 while `RHClose.lean` had changed at 13:27. The audit therefore imports
the current frontier modules explicitly rather than trusting the stale umbrella
artifact. This raised the observed environment from 3,363 to 4,044
declarations and added the missing octant/metric/JL/Wick/three-color modules.

A subsequent whole-source filename sweep found another important orphan:
`CanonicalPressureLift.lean` is not imported by `RHClose.lean`. It was therefore
not part of the 4,044-declaration graph. A direct two-thread, 12 GiB-cap Lean
check of that module exits successfully; all eighteen selected declarations
print only `propext`, `Classical.choice`, and `Quot.sound`.

## The actual terminal routes

| route | proof-closure declarations | what it consumes | status of its input |
|---|---:|---|---|
| `AnthropicFLTTraceAdapter.riemannHypothesis_of_anthropicFLTSecondMomentSupplier` | 267 | full-variance coherent trace plus orientation energy | typed supplier exists, but the complete two-orientation normalization forces the already-recorded half-gap obstruction |
| `GoldenPrimeToothWeight.rh_of_golden_primeToothSpectralFloors` | 220 | tooth blocks, positive supports, a window lift, and two limits | largest correctly normalized finite `1/8` chain |
| `GoldenHorizonTraceClose.riemannHypothesis_of_goldenHorizonSecondMomentLimits` | 185 | coherent trace and orientation-energy limits | complete-wave consumer; two second-moment identifications remain |
| `ThreeColorHalfClose.riemannHypothesis_of_threeColorHorizonLimits` | 174 | two exact color halves plus two limits | corrected normalization, but no external producer of the supplier |
| `GoldenDiagonalPencil.rh_of_golden_windowLiftEstimates` | 174 | one fixed linear carrier and two limits | exact matrix adapter, but the one-vector carrier is less flexible than the tooth-resolved form |
| `ToothResolvedCarrier.rh_of_golden_toothResolvedWindowLiftEstimates` | 174 | a tooth-resolved window-lift supplier | exact consumer fed by the 220-declaration prime-tooth route |

The largest proof closure is not automatically the best mathematics. The
Anthropic second-moment route contains more declarations because it incorporates
the compact covariance quadrature, but its old full-variance identification is
incompatible with the corrected `1/8` normalization. The prime-tooth route is
the most developed terminal chain whose finite normalization is presently
consistent.

## What is already stitched on the tooth-resolved backbone

The following is one continuous, type-correct finite chain.

1. `ToothResolvedCarrier` separates every prime-power tooth and proves its
   Hecke/Ward energy is nonnegative. A pointwise tooth realization identifies
   this energy with the literal finite Pólya prime sum
   (`ToothResolvedCarrier.lean:93-107`).
2. A finite positive tooth block is represented by `ToothEnergyBlock`
   (`ToothResolvedCarrier.lean:158-176`).
3. The square-root adapter realizes the exact subtraction of one eighth
   (`ToothResolvedCarrier.lean:200-216`).
4. `PrimeToothSpectralFloors` records the positive support and the actual local
   lower bound (`GoldenPrimeToothWeight.lean:58-70`). The forced weight
   `16*kappa/q`, together with `q >= 2`, gives the local and summed `1/8`
   inequalities (`GoldenPrimeToothWeight.lean:72-123`).
5. `GoldenToothResolvedWindowLiftEstimates.ofPrimeToothSpectralFloors` builds
   the finite adapter portion of the terminal interface
   (`GoldenPrimeToothWeight.lean:125-169`).
6. `rh_of_golden_primeToothSpectralFloors` composes that object with the exact
   Pólya/RH consumer (`GoldenPrimeToothWeight.lean:171-206`).
7. `ThetaDegeneracyTooth` makes the positive support concrete: mass scaling
   identifies it with the degree-zero character lattice
   (`ThetaDegeneracyTooth.lean:181-219`). It also factors each Hecke tooth as
   one half of the odd degeneracy norm and constructs the tooth-resolved theta
   coefficient carrier (`ThetaDegeneracyTooth.lean:401-470`).
8. `PressureBesselSupplier` supplies a canonical square-root source for every
   prime-power tooth and proves the exact squared-modulus energy identity
   (`PressureBesselSupplier.lean:568-602`). Its integral FLT-shaped theorem
   converts coefficient realization plus the finite output bound into a
   uniform form bound (`PressureBesselSupplier.lean:796-826`).
9. The root-orphaned `CanonicalPressureLift` goes further: it constructs the
   normalized tooth Gram, Moore--Penrose lift, least positive eigenvalue at
   every tooth, automatic zero-mode removal, and the fully constructed finite
   FLT-shaped form estimate (`CanonicalPressureLift.lean:20-329`,
   `CanonicalPressureLift.lean:578-629`). Thus neither the finite spectral
   floor nor the finite inverse solve remains a construction target.

These are not merely analogous statements: the declaration graph contains
the exact type edges

```text
ThetaDegeneracyTooth.eichlerCuspidalSpectralFloors
    -> GoldenPrimeToothWeight.PrimeToothSpectralFloors

GoldenPrimeToothWeight.GoldenToothResolvedWindowLiftEstimates
  .ofPrimeToothSpectralFloors
    -> ToothResolvedCarrier.GoldenToothResolvedWindowLiftEstimates

GoldenPrimeToothWeight.rh_of_golden_primeToothSpectralFloors
    -> ToothResolvedCarrier.rh_of_golden_toothResolvedWindowLiftEstimates
    -> InvoluteQToP / GoldenEighth / PolyaWeightedIdentity
    -> RiemannHypothesis
```

The pressure and Bessel declarations are adjacent suppliers to this backbone,
but are not yet proof dependencies of the terminal theorem because their
conclusions are **bounds**, whereas the terminal interface requires **two
asymptotic equalities**.

## What the metric/octant backbone actually proves

This is a second, internally connected finite chain.

1. The uniform octant pairing is exactly three nested Boolean half-averages;
   its selected face wave is exactly photon plus the golden `A2` Gram
   (`OctantUniformQuotient.lean:71-145`).
2. The matching energy kills the pure photon and gives the positive `A2`
   energy with the exact normalization (`OctantMatchingEnergy.lean:42-87`).
3. At level 167 the actual columns `delta_4-delta_6` and
   `delta_7-delta_8` give an exact reciprocal-Eichler isometry and intertwiner
   (`FaceBrandtMetric167.lean:35-55`, `FaceBrandtMetric167.lean:72-114`).
4. The compressed level-167 Brandt square has intrinsic trace exactly 3
   (`FaceBrandtMetric167.lean:124-138`).
5. `GoldenMetricTraceTransport` proves the general metric compression theorem,
   preserves the complete squared Hecke sum, and sums it over every golden
   orbit copy with multiplicity (`GoldenMetricTraceTransport.lean:104-162`,
   `GoldenMetricTraceTransport.lean:233-295`).

This backbone does **not** currently feed the tooth-resolved terminal or the
three-color terminal. Its tower structures require a supplied
`GoldenPrimeWaveFamily`, a supplied signed shell family, and a supplied metric
embedding at every level. The level-167 theorem is one concrete instance,
not a cofinal constructor.

## The exact frontier cut

There are three non-interchangeable gaps.

### 1. The all-level arithmetic family

`GoldenPrimeWaveFamily` stores the correct global object: every golden level,
every orbit copy, every `Q <= P`, both conjugate waves, the ramified endpoint
sign, and the complementary cuspidal trace
(`InvoluteQToP.lean:522-554`). Its own source explicitly labels it an
interface rather than an existence theorem (`InvoluteQToP.lean:533-535`).
The full declaration graph finds no constructor outside the autogenerated
structure constructor `GoldenPrimeWaveFamily.mk`.

### 2. The cofinal window coefficient realization

The prime-tooth terminal still requires one fixed linear lift for all windows
and, for every window, both

```text
tooth energy  -> full archimedean energy + finite prime energy,
weighted tooth norm -> Pólya variance.
```

Those are exactly `henergy` and `hnorm` in
`GoldenPrimeToothWeight.lean:188-201`; they are passed unchanged to the
terminal theorem. Existing PNT/quadrature modules prove the scalar limits,
and existing pressure/Bessel modules prove finite bounds, but no theorem
identifies a single actual coefficient family with both scalar quantities.
A bound cannot be coerced into either required equality.

### 3. The operator-equivariant color quotient

`ThreeColorHorizonLimits` requires two exact halves and the quarter-variance
trace limit (`ThreeColorHalfClose.lean:82-115`). The graph finds no declaration
outside `ThreeColorHalfClose` whose type mentions this structure. Therefore
the octant identity has not been transported into that terminal interface.
The missing statement is not `(1/2)^3 = 1/8`; it is an all-level intertwining
map proving that the two Boolean quotient operations commute with the actual
complete Hecke coefficient construction.

## Consequence for the proof chase

**Recovery correction.** The FLT/class-set-to-`HeckeTower` prioritization in
the final paragraphs of this section was an inferred implementation choice,
not a conclusion of the controlling proof path. It is withdrawn as a strategy
lock. The source-coupled finite bridge is now handled by
`GoldenWaveShellBridge`: the stored scalar waves determine the intrinsic
affine shell, and a supplied metric packet family turns their sum into the
literal compressed ambient trace. FLT/Jacquet--Langlands remains one possible
producer of the all-level family, not a prerequisite or established next step.

No honest Lean edit can close the present graph by merely composing existing
declarations: the available conclusions and the remaining terminal premises
have different logical strength. Adding another wrapper would only rename
the same frontier.

The earlier version of this audit promoted the tooth-resolved coefficient
realization as the next target. That prioritization was premature. It confused
a finite solver with the shared arithmetic spine and treated `167`, the
golden-level family, and the continuum limit as competing routes.

The intended construction has three scales. The inner Hecke prime `q = 2`
fixes the golden coefficient `1/8`; the outer level `P = 167` is the first
concrete metric-corrected Brandt realization; and a cofinal family of outer
golden levels `P` must carry every inner `Q` (and the required prime powers)
through the `Q -> P` endpoint involution. The continuum limit then identifies
that same finite complete-wave quadratic form with the Pólya residual.

The retained Anthropic FLT sources already define quaternionic class-set Hecke
matrices at prime indices and prove commutation, degeneracy, weighted-adjoint,
and Atkin--Lehner laws under their arithmetic hypotheses. RHClose already
proves what follows once an all-index `HeckeTower` and its golden packets are
available. The central construction target is therefore the adapter from
those actual class-set prime operators to RHClose's all-index tower: extend
them through Hecke multiplicativity and prime-power recursion, prove the count
matrices remain nonnegative, identify the ramified operator with the endpoint
involution, and transport the golden packet at every selected level. This is
the common input to the tooth, metric, three-color, Wick, and pressure modules;
none should be promoted to the global strategy before that adapter exists.

After the tower adapter, the remaining RH-strength assertion is the cofinal
finite-to-continuum comparison already isolated as
`GoldenPrimeWaveResidualMatch`. The useful downstream question is then which
existing realization—metric packets, color quotients, or tooth-resolved
coefficients—proves that comparison with the weakest additional estimate.

RH is therefore not proved in the current library. The graph does, however,
show that the finite `1/8` algebra, Ward positivity, square-root adapter,
theta/odd-edge factorization, metric trace transport, and scalar Pólya limits
are already separate verified components. The remaining mathematical seam
is the all-level arithmetic/window realization, not another normalization
identity.
