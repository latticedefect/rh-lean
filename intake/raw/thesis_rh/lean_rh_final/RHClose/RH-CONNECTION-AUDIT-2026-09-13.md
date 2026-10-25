# RHClose connection audit — 2026-09-13

## Result

**RH is not proved by the present library.**  The reverse dependency map finds
no hidden inhabitant of any terminal RH interface.  The strongest connected
route is the golden complete-wave route, and its exact remaining input is a
cofinal arithmetic/operator realization of two second moments.

This is narrower than “prove another convergence wrapper.”  RHClose already
has the finite operator inequality, the scalar prime/archimedean limits, and
the continuum variance identity.  What it does not yet have is a theorem that
identifies the finite Brandt/Hecke operator quantities with those scalar
quadratures along a cofinal family.

## Lean-generated dependency map

[`DependencyMap.lean`](DependencyMap.lean) implements two commands:

- `#rhclose_deps d names...` reads each declaration's type and value with
  Lean's environment API and emits a depth-bounded RHClose dependency graph
  ([lines 17–78](DependencyMap.lean#L17-L78)).
- `#rhclose_type_users names...` scans imported and local declarations and
  prints every RHClose declaration whose **type** mentions the target
  ([lines 80–94](DependencyMap.lean#L80-L94)).

The reproducible reverse-map query is
[`verification/September13RHReverseTypeMap.lean`](verification/September13RHReverseTypeMap.lean):
terminal interfaces are queried at
[lines 30–47](verification/September13RHReverseTypeMap.lean#L30-L47), and the
finite/continuum objects at
[lines 49–55](verification/September13RHReverseTypeMap.lean#L49-L55).

The reverse map gives the following structural facts.

| Door or interface | Existing typed users | Existing typed supplier |
|---|---|---|
| weighted/centered Lee–Yang representation | terminal RH consumers | none |
| `SpectralApprox`, `HermitianApprox`, `EichlerApprox` | adapters and terminal RH consumers | none |
| `StepClosure` / `GoldenStepClosure` | terminal RH consumer | none |
| `MertensSqrt` | its analytic implication chain to RH | none |
| `ArchDominatesComb` | its RH equivalence | none |
| `Lambda' ≤ 0` / `LambdaDN Phi ≤ 0` | Newman/Lambda equivalences and consumers | none |
| `GoldenPrimeWaveDirichletMatch` | terminal consumer and window-lift adapter | no `GoldenWindowLiftEstimates` inhabitant |
| `GoldenHorizonSecondMomentLimits` | `SharpGap` and RH consumers | none |

The relevant terminal declarations themselves are visible at:

- weighted and centered Lee–Yang consumers:
  [`LeeYangDoor.lean:237`](LeeYangDoor.lean#L237) and
  [`LeeYangDoor.lean:311`](LeeYangDoor.lean#L311);
- spectral and Eichler consumers:
  [`SpectralDoor.lean:99`](SpectralDoor.lean#L99) and
  [`SpectralDoor.lean:169`](SpectralDoor.lean#L169);
- golden step closure:
  [`GoldenLadder.lean:84–91`](GoldenLadder.lean#L84-L91);
- Mertens-to-RH:
  [`MoebiusDoor.lean:81`](MoebiusDoor.lean#L81) and
  [`MoebiusDoor.lean:525`](MoebiusDoor.lean#L525);
- archimedean dominance equivalence:
  [`ArchDominance.lean:69–87`](ArchDominance.lean#L69-L87);
- Newman equivalence:
  [`NewmanGeneral.lean:880`](NewmanGeneral.lean#L880).

## Strongest connected route

The existing route is:

```text
cofinal GoldenPrimeWaveFamily + actual coefficient maps
                         |
                         v
       horizonOrientationEnergy(P, f)
                         >=
       (1/8) coherentHorizonTraceSquare(P, f)
              |                         |
       missing realization       missing realization
              |                         |
              v                         v
       polyaWeightedEnergy(f)     variance(f, polyaMeasure)
              \_________________________/
                          |
                       SharpGap
                          |
                          v
                          RH
```

The finite quantities are not schematic:

- `horizonOrientationEnergy` sums the squared forward and reflected complete
  Hecke waves after each wave has been assembled
  ([`GoldenHorizonTraceClose.lean:44–52`](GoldenHorizonTraceClose.lean#L44-L52)).
- `coherentHorizonTraceSquare` is the trace square of one all-tooth Hecke
  operator and therefore retains every cross-tooth term
  ([lines 54–62](GoldenHorizonTraceClose.lean#L54-L62)).
- the exact golden identity is
  `orientationEnergy = (1/8) traceSquare + nonnegative remainder`
  ([lines 72–94](GoldenHorizonTraceClose.lean#L72-L94)).
- the two missing limits are fields of
  `GoldenHorizonSecondMomentLimits`
  ([lines 96–119](GoldenHorizonTraceClose.lean#L96-L119)).
- those fields imply `SharpGap`, and then RH, with no further mathematical
  premise ([lines 121–161](GoldenHorizonTraceClose.lean#L121-L161)).

## Existing pieces that reach the two missing vertical arrows

### 1. Scalar energy side

Along any cofinal endpoint sequence, the existing scalar finite packing energy
converges to the full weighted prime energy plus a compact archimedean integral
([`GoldenHorizonRelativeKernel.lean:466–513`](GoldenHorizonRelativeKernel.lean#L466-L513)).
The candidate horizon kernel integrates to the full weighted Lévy energy
([lines 515–560](GoldenHorizonRelativeKernel.lean#L515-L560)).

Therefore the scalar Pólya-energy limit is substantially built.  The missing
statement is an equality, asymptotic equality, or one-sided estimate connecting
this scalar packing energy to `horizonOrientationEnergy` for **actual**
level-dependent Brandt/Hecke coefficient maps.

### 2. Variance side

The compensated horizon profile changes the moving-PNT density exactly into
`Λ(n)/n` ([`GoldenHorizonVarianceQuadrature.lean:30–96`](GoldenHorizonVarianceQuadrature.lean#L30-L96)).
The compact full-shell and lower-shell sums converge to ordinary Lebesgue
quadrature ([lines 154–204](GoldenHorizonVarianceQuadrature.lean#L154-L204)).
Separately, the four oriented Weyl channels have norm exactly one eighth of
Pólya variance
([`GoldenWeylVarianceDensity.lean:208`](GoldenWeylVarianceDensity.lean#L208)).

The new `GoldenHorizonCovarianceQuadrature` removes the apparent dimensional
gap.  The full double-shell squared difference is exactly the determinant of
three one-dimensional moment sums
([`GoldenHorizonCovarianceQuadrature.lean:59–129`](GoldenHorizonCovarianceQuadrature.lean#L59-L129)).
For the literal `Λ(n)/n` horizon masses, this is an exact equality with three
existing radial sums ([lines 131–162](GoldenHorizonCovarianceQuadrature.lean#L131-L162));
their existing convergence theorem gives the compact two-endpoint covariance
limit ([lines 164–199](GoldenHorizonCovarianceQuadrature.lean#L164-L199)).

Thus no independent two-dimensional PNT theorem is required.  The missing
statement is now specifically the arithmetic realization connecting the
coherent Hecke trace square to this explicit finite double-shell covariance,
followed by removal of the compact cutoff.

### 3. Anthropic FLT cut-trace supplier

The full pinned Anthropic FLT tree contains stronger automorphic modules that
were absent from the first selected bundle.  The exact theorem/proof pairs for
the following are now retained under
`../../external/anthropic_flt_selected_2026_09_12`:

1. construction of a complete fixed-level orthonormal cuspidal basis;
2. equality of the fixed-Hecke-class basis sum with `cutTrace`;
3. the associated spectral `HasSum`; and
4. the two-point cusp-projection kernel.

These supply the general automorphic Parseval/cut-trace architecture.  They do
not themselves match the concrete RHClose Brandt matrix, its reciprocal
Eichler normalization, and the horizon masses to the selected adelic
convolution data.

[`AnthropicFLTTraceAdapter.lean`](AnthropicFLTTraceAdapter.lean) makes this
boundary executable.  `CuspidalCutTraceExpansion` represents the upstream
finite packet equality; `BrandtCutTraceWeld` asks only for equality of the
concrete coherent trace square with that cut trace; and
`BrandtCovarianceWeld` asks for equality of the packet sum with the explicit
horizon covariance.  The three equalities compose exactly, preserving every
cross-packet term.  A levelwise family plus the existing three-moment
quadrature supplies the coherent-trace limit, and `SecondMomentSupplier`
converts the result to the existing `GoldenHorizonSecondMomentLimits` consumer.

[`JacquetLanglandsAdelicLift.lean`](JacquetLanglandsAdelicLift.lean) supplies
the missing intermediate shape more precisely than the thesis's old
`brandt_eq_newform_hecke` axiom.  `NormalizedHeckeLift` contains one common
invertible map, all Hecke intertwiners, and the exact
Eichler--Petersson normalization.  Its derived theorems transport the complete
operator, every cross-tooth term, the squared trace, and the complete-wave norm.

The finite normalization itself is now constructed, rather than requested.
`eichlerNormalization = diagonal(1/sqrt(weight))` and its inverse
`eichlerDenormalization = diagonal(sqrt(weight))` build
`canonicalNormalizedHeckeLift` for every positive Eichler metric.  This removes
the matrix square-root/isometry issue but does not assert an arithmetic JL
correspondence: its conjugated `adelicHecke` matrices still have to be identified
with the concrete Anthropic convolution operators.
`CanonicalCenteredCutTraceMatch` is the resulting minimal finite interface:
the normalization and photon cancellation are theorems, so its only new
mathematical equality is the canonical normalized cusp-trace/cut-trace match.

The common finite spectral decomposition is now discharged too.  Eichler
detailed balance makes every canonical normalized Hecke matrix symmetric
([`JacquetLanglandsAdelicLift.lean:138-165`](JacquetLanglandsAdelicLift.lean#L138-L165));
the tower's all-index commutation survives the cast and normalization
([lines 167-217](JacquetLanglandsAdelicLift.lean#L167-L217)).  The corresponding
Euclidean endomorphisms are pairwise commuting and symmetric, so Mathlib's
family spectral theorem proves that their complete joint eigenspaces span and
form an internal orthogonal direct sum
([lines 219-282](JacquetLanglandsAdelicLift.lean#L219-L282)).  A simultaneous
Brandt eigenbasis is therefore not an additional arithmetic hypothesis.

The selected Anthropic source already reaches further on the quaternionic
side than a raw Brandt table.  It defines all-prime class-set vertex Hecke
matrices and their commutation laws
([`Def_CerednikDrinfeld_ClassSetGraph.lean:63–96`](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_CerednikDrinfeld_ClassSetGraph.lean#L63-L96)),
constructs class-set/supersingular-place equivalences intertwining every prime
edge Hecke operator
([`Thm_CerednikDrinfeld_exists_equiv_classSet_ssPlaces_degeneracy_hecke_comm.lean:26–48`](../../external/anthropic_flt_selected_2026_09_12/Theorems/Thm_CerednikDrinfeld_exists_equiv_classSet_ssPlaces_degeneracy_hecke_comm.lean#L26-L48)),
and constructs a ribbon-kernel linear equivalence preserving the ribbon Gram
exactly
([`Thm_CerednikDrinfeld_exists_ribbonKernel_linearEquiv_ribbonGram_eq_of_equiv.lean:9–16`](../../external/anthropic_flt_selected_2026_09_12/Theorems/Thm_CerednikDrinfeld_exists_ribbonKernel_linearEquiv_ribbonGram_eq_of_equiv.lean#L9-L16)).
No selected theorem then identifies this class-set/ribbon representation with
the orthonormal cuspidal automorphic basis.  That last crossing is the precise
Jacquet--Langlands seam.

The retained Langlands--Tunnell converse source narrows that seam further.  Its
public cusp theorem exposes only `AgreesAwayFromFinite Pi Φ'`, but its exact
solution takes `Φ'` to be `withLevel Pi N hN`, copying `Pi.a` and `Pi.b`
definitionally and proving agreement with the empty exceptional set.  Thus
all-place Hecke coefficients are present in the witness but hidden by the
public interface.  A stronger exported theorem can expose them without a new
analytic proof.  It still begins with a supplied `HeckeEigensystem`; it does
not turn the local Brandt joint characters into those objects or prove the
required cuspidal multiplicity/completeness and trace identity.  Exact line
references are recorded in
[`ANTHROPIC_LANGLANDS_TUNNELL_JL_EXACTNESS_2026-09-13.md`](ANTHROPIC_LANGLANDS_TUNNELL_JL_EXACTNESS_2026-09-13.md).

A shorter retained theorem is preferable for this project.  Over `ℚ`,
`exists_level_isArithGenuineCuspRealizable_of_continuous_cuspidal_heckeEigen_rat`
turns an explicit nonzero continuous adelic cusp function satisfying the
automorphic, growth, spherical, Hecke and central eigenlaws directly into an
arithmetically genuine cusp realization with the exact supplied `a,b`
coefficients.  Thus the missing arithmetic crossing can be isolated as the
classical Jacquet--Langlands construction of that function from each Brandt
joint packet, without forcing the longer converse-theorem route.

There is a necessary one-dimensional correction.  Jacquet--Langlands and the
Anthropic orthonormal basis concern the cuspidal sector, while
`coherentHorizonTraceSquare` is initially a full Brandt-space trace.
`CutTraceMatch` therefore records

```text
full adelic trace square = photon contribution + cuspidal FLT cut trace
```

and requires the photon contribution to vanish before constructing
`BrandtCutTraceWeld`.  This prevents the Eisenstein line from being silently
absorbed into a cuspidal Parseval identity.

[`PhotonWardCentering.lean`](PhotonWardCentering.lean) now proves that this
finite cancellation is always available without changing any prime tooth.
The lower-shell support contains `n = 1`; since `T₁ = I`, changing only its
base coefficient by the exact coherent Ward moment makes

```text
complete coherent Hecke operator * photon = 0.
```

`CenteredHorizonCutTraceMatch` threads that theorem into the JL/FLT adapter.
It no longer stores photon cancellation as an independent hypothesis.  What
remains is the genuine cuspidal statement: the centered adelic trace square
must be identified with the FLT cut trace.

## New finite bridges from this pass

These results strengthen the finite side but do not manufacture the missing
cofinal realization.

1. The golden jitterbug matching energy is exactly `32` times the transverse
   `A₂` norm, kills the photon mode, and is nonnegative
   ([`OctantMatchingEnergy.lean:45–87`](OctantMatchingEnergy.lean#L45-L87)).
   This is a genuine spherical operator consumer of the existing `A₂` metric.

2. Both strict-golden trace signs use the same metric frame.  Every affine
   shell is self-adjoint, shells commute, and the same frame intertwines them
   ([`SignedMetricCovariantGolden.lean:42–101`](SignedMetricCovariantGolden.lean#L42-L101)).
   Two conjugate eigenvalue waves uniquely determine the affine coefficients
   ([lines 103–146](SignedMetricCovariantGolden.lean#L103-L146)).  The
   level-indexed interface deliberately leaves the actual Brandt embedding and
   arithmetic coefficients to be supplied
   ([lines 148–190](SignedMetricCovariantGolden.lean#L148-L190)).

Together these show that neither the sign alternation nor the finite
`A₂`/spherical metric is the obstruction.

## Other routes checked

- **de Bruijn budget:** the infinite-product limit theorem is clean conditional
  on the finite polynomial real-zero theorem
  ([`BudgetTransformLimit.lean:278–306`](BudgetTransformLimit.lean#L278-L306)).
  The required finite theorem is still the declaration at
  [`DeBruijnBudget.lean:485`](DeBruijnBudget.lean#L485), whose axiom audit
  contains `sorryAx`.  There is also no current bridge from `budgetTransform`
  to the actual `Phi`/`Xi` target.
- **Lambda/Newman:** `rh_of_lambda'_nonpos` is a clean consumer
  ([`LambdaClass.lean:99–108`](LambdaClass.lean#L99-L108)), but the unconditional
  comparison `lambda_le_lambda'` still contains its unresolved branch
  ([lines 73–90](LambdaClass.lean#L73-L90)).
- **ground energy:** nonnegativity is exactly RH-equivalent
  ([`GroundEnergySequence.lean:77–88`](GroundEnergySequence.lean#L77-L88)), but
  the available Lévy floor is only `4/sqrt(x) - κ(x)`
  ([`LevyFloor.lean:113–134`](LevyFloor.lean#L113-L134)); it does not supply
  nonnegativity.
- **direct golden lift:** `GoldenWindowLiftEstimates` still asks for its energy
  and norm limits
  ([`GoldenDiagonalPencil.lean:300–325`](GoldenDiagonalPencil.lean#L300-L325)).
  The tooth-resolved carrier makes the arithmetic indices more faithful but
  retains the same two analytic inputs
  ([`ToothResolvedCarrier.lean:221–248`](ToothResolvedCarrier.lean#L221-L248)).

## Exact next theorems to seek after finite spectral Parseval

`CanonicalHeckePacketTrace.lean` removes two items from the preceding list.
The complete canonical operator is proved Hermitian
([lines 71–81](CanonicalHeckePacketTrace.lean#L71-L81)), and its trace square is
proved to be the sum, with multiplicity, of its squared eigenvalues
([lines 39–105](CanonicalHeckePacketTrace.lean#L39-L105)).  The terms are
nonnegative ([lines 107–112](CanonicalHeckePacketTrace.lean#L107-L112)).  This
canonical construction directly inhabits both `CuspidalCutTraceExpansion` and
`BrandtCutTraceWeld`
([lines 114–136](CanonicalHeckePacketTrace.lean#L114-L136)); no automorphic
trace formula is needed merely to obtain the finite packet expansion.

The RH-only frontier is therefore two explicit comparisons:

1. At each cofinal golden level, identify the canonical squared-packet sum
   with `compactHorizonPairCovariance`, exactly or with an error tending to
   zero, and exhaust the compact cutoff.  Exact levelwise equality already
   feeds the proved three-moment quadrature
   ([lines 154–188](CanonicalHeckePacketTrace.lean#L154-L188)).
2. Prove that `horizonMirrorRemainder - goldenPolyaLevelResidual → 0` for
   the same coefficients.  The exact finite decomposition plus the already
   proved residual limit then supplies the former orientation-energy limit
   ([lines 190–246](CanonicalHeckePacketTrace.lean#L190-L246)).

These comparisons construct the two inputs consumed by
`GoldenHorizonSecondMomentLimits`, after which the existing Lean theorem gives
the sharp Pólya gap and RH.  Classical Jacquet--Langlands and the Anthropic FLT
trace formula remain possible tools for the first comparison, but they are no
longer mandatory intermediate structures in the Lean proof path.  Neither
comparison has yet been established.

There is, however, a decisive structural warning on the old normalization of
this route.  The unsplit
weighted parallelogram identity proves at every finite level

```text
(1/2) * coherentHorizonTraceSquare <= horizonOrientationEnergy.
```

See
[`CanonicalHeckePacketTrace.lean:248–320`](CanonicalHeckePacketTrace.lean#L248-L320).
Thus the two fields of `GoldenHorizonSecondMomentLimits` imply the universal
`StrongHalfGap`, four times the intended `1/8` constant.  Lean also proves that
one certified admissible window below the half-gap rules out that supplier
([lines 322–335](CanonicalHeckePacketTrace.lean#L322-L335)).  The existing
floating Pólya probe gives ratios near `0.125`, but its own receipt marks it
uncertified, so it is evidence of a route obstruction rather than a formal
no-go theorem.

This rules out only the one-stage identification of the intermediate coherent
trace with full Pólya variance.  `ThreeColorHalfClose.lean` now records the
corrected three-color normalization.  Its exact scalar theorems prove

```text
(1/2) * (1/2) * (1/2) = 1/8
```

and identify that product with both the spherical-octant fraction and the
golden `q=2` phase
([lines 44–64](ThreeColorHalfClose.lean#L44-L64)).  Its supplier exposes a
pre-color moment and a first-color moment, requires two exact finite half
identities, and therefore makes the coherent trace tend to one quarter of
full variance rather than full variance
([lines 82–137](ThreeColorHalfClose.lean#L82-L137)).  The existing
forward/reflected parallelogram inequality is then the third half, yielding
the sharp `1/8` gap and the conditional RH conclusion
([lines 139–174](ThreeColorHalfClose.lean#L139-L174)).

The exact remaining finite obligation is to construct those first two color
moments on the actual Hecke carrier and prove their operator-equivariant half
identities.  Uniform eight-octant measure, the photon-plus-`A₂` quotient, and
the scalar eighth are already proved.  In fact the face pairing itself is
already three nested half-averages for arbitrary waves
([`OctantUniformQuotient.lean:108–120`](OctantUniformQuotient.lean#L108-L120)).
The open theorem is the transport of those concrete averages through the
Brandt/Hecke intertwiner.  Deligne/Ramanujan controls the local
critical-circle spectrum but does not by itself construct the required color
quotients.  The linear `GoldenPrimeWaveDirichletMatch` and tooth-resolved
routes remain available; the complete trace route is no longer rejected
merely because its final parallelogram stage carries a factor `1/2`.

At level `167`, that transport is now concrete.  `FaceBrandtMetric167.lean`
encodes receipt 198's columns `delta_4-delta_6` and `delta_7-delta_8`, then
checks their exact intertwining with the literal `B_2(167)` and their
reciprocal-Eichler Gram `2I`
([lines 33–68](FaceBrandtMetric167.lean#L33-L68)).  Composing those columns
with the existing `octantToGolden` frame produces a `15 x 2` map that is
simultaneously an exact `A₂`-to-Eichler isometry and an intertwiner for the
metric-covariant golden generator
([lines 70–111](FaceBrandtMetric167.lean#L70-L111)).  Thus the base-level
metric mismatch is repaired.  The remaining color theorem is the compatible
construction over every golden level, followed by the cofinal moment limits.

The trace consequence is now reusable rather than confined to `167`.
`GoldenMetricTraceTransport.lean` constructs the exact metric left inverse and
proves that isometry plus intertwining recovers the intrinsic golden operator
([lines 41–94](GoldenMetricTraceTransport.lean#L41-L94)).  It then proves that
the complete finite Hecke sum can be assembled and squared before compression,
with the resulting trace exactly equal to the intrinsic packet-square trace
([lines 103–162](GoldenMetricTraceTransport.lean#L103-L162)).  Hence all
cross-`q` and cross-prime-power terms survive the transport.

The family wrapper ranges over `GoldenPrimeWaveFamily`, so the varying outer
levels are the selected golden primes `P`; it does not require the construction
at arbitrary non-golden primes.  Its exact moving-wave theorem retains all and
only the Hecke primes `Q <= P`; the general finite-support theorem also permits
the prime-power teeth.  The full wrapper retains every dependent orbit copy,
records pairwise metric orthogonality, and sums the trace identity with actual
multiplicity ([lines 164–293](GoldenMetricTraceTransport.lean#L164-L293)).
Here the selected golden levels mean the resonance family
`X^2+X-1 | charpoly(B_2(P))`, not the broader inert set `(5/P)=-1`.  The
general global option of an all-prime cofinal tower is still compatible by
allowing the orbit type to be empty at non-resonant levels.
The new level-167 specialization recovers the golden operator and computes the
compressed `B_2(167)^2` trace as exactly `3`.  What is still missing is the
actual compatible packet family over a cofinal sequence of golden primes and
the two finite color-half trace identities, not the trace algebra itself.

## Verification boundary

The dependency tooling and the selected route audits compile under the local
RHClose toolchain.  The two finite-adjacency modules, the covariance module,
the new FLT adapter, the photon-centering module, and the simultaneous
Jacquet--Langlands module were
checked in a serialized Lean lane with two Lean
threads and a 6 GiB memory cap.  The five new adapter declarations and the 19
previously selected declarations, together with all five photon-centering
declarations and twenty-seven selected Jacquet--Langlands declarations, use only
`propext`, `Classical.choice`, and `Quot.sound`;
no `sorryAx`.  The twelve selected `CanonicalHeckePacketTrace` declarations also
use exactly that standard trio.  The seven selected `ThreeColorHalfClose`
declarations, six selected `FaceBrandtMetric167` declarations, and eleven
selected `GoldenMetricTraceTransport` declarations likewise use exactly that
trio and no `sorryAx`.  The 4 GiB adapter attempt stopped during imports
with Lean's interpreter memory exception; the authorized serialized 6 GiB
retry passed.  This verification establishes the stated finite algebra,
covariance reduction, and conditional implication structure.  It does **not**
compile the Lean 4.33.1 Anthropic source under Lean 4.28, establish the missing
cofinal arithmetic/operator realization, or prove RH.
