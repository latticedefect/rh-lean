# Independent review of the V115 concrete model

2026-10-29. Reviewed by `desert_dimensions`. This is an independent review
of the modules below, not an independent review of `ClockAlgebra.lean`,
which I authored. Its checked statements are inputs to this review.
No existing module was edited for this review.

## Original lattice and the physical scale

`OriginalOctavians24.lean` was compared byte-for-byte with the original
`lean-generations-2026-10-26/Generations/Octavians24.lean`; they agree.
`OctavianLattice.latticeVec` uses that imported `Generations.octB`, not a
new basis or an externally supplied list of shell points.

`IsOctavian k` means exactly that the integer-stored vector k lies in the
integer span of `octB`. Its physical meaning is k/12. The theorem
`mem_shell` characterizes the complete shell by this membership and
`Generations.normZ k = 144*n`. The coordinate box does not restrict the
intended set: the proved coordinate bound puts every such vector inside
the box. This handles n=0 as well, while subsequent rotation and
antipodal statements explicitly require n at least 1.

Shell nonemptiness is not assumed from a theta-series count. The four
square lift has an explicit coordinate preimage in the original basis,
and its norm is exactly 144 times the four-square sum. Lagrange's theorem
then supplies a point of every natural norm. The resulting cardinality
positivity makes the later normalization nonvacuous. The polynomial
cardinality upper bound is coarse but is a bound on this complete shell.

The later `ShellGrowth.shell_card_quartic_bound` improves that bound to
`|shell n| ≤ 25^8*n^4` for n at least 1, without a theta-series formula.
Every coordinate has square at most 144*n, so the same canonical shell
lies in the integer box of radius floor(sqrt(144*n)). The exact side
bound `(2*floor(sqrt(144*n))+1)^2 ≤ 625*n` yields the stated eighth-power
box count. The new box is used only to bound the existing shell, not to
redefine or sample it. See `ShellGrowth.lean:10` and `:47`; the clean
`shell_growth_check.log` reports only the usual Lean axioms.

The conjugation map retains coordinate zero and negates the other seven.
The proved coefficient transformation is compatible with the nonsymmetric
original lattice basis. It preserves shell membership and has an actual
involutive subtype equivalence. This is octavian conjugation; it is not
ordinary field complex conjugation, and it is not the antipodal map.
The antipodal map is used separately for the collision-count lower bound.

`PhysicalLifts.physicalVec_norm_shell` proves the physical norm is n.
`physicalVec_clockRotation` proves that normalized left rotation is
unchanged by the positive factor 1/12. Thus storing integer coordinates
does not introduce a factor 12 into the orthogonal action. In contrast,
an unnormalized two-step product must use physicalVec: using castZ in
that raw product would introduce a spurious height phase from 144.

## Euclidean metric and inverses

`MetricCoordinates.weigh` multiplies each coordinate by the square root
of the original metric weights (1,2,3,6,1,2,3,6). Its inverse divides by
those positive roots. The resulting `coordinateEquiv` is correctly a
linear equivalence, not an assertion that the ordinary function-space
norm was already the octavian Euclidean norm.

`ClockGeometry.weigh_normSq` and `normSq_unweigh` supply the exact metric
bridge. `clockRotation` is the normalized original left multiplication
transported through this bridge. Its norm preservation is proved, and
its inverse is the rotation of octConj x. No associative multiplication
of three octavians is used to replace a composition of linear maps.
`clockRotation_symm_eq` is the correct inverse identity; replacing
conjugation by negation would be incorrect for general shell elements.

## Collision normalization

`clockCollision` is explicitly equality of the two actual degree-eight
polynomial profiles, as functions on all VecR. The pairing count includes
both the diagonal and the antipodal graph. They are disjoint on every
positive shell, and both have cardinality equal to the shell. Thus
`collisionNormalization_two_le` establishes a lower bound for the defined
actual relation, rather than assuming a relation with desired properties.

The added `clockCollision_iff_rotated` has the correct scaling:
both normalized profiles divide the raw polynomial by (144*n)^4.
This common nonzero factor cancels. The earlier alias-rewriting error
was repaired; `collision_normalization_rotated_final.log` is clean and
contains no `sorryAx`. Its superseded failed log is not proof evidence.

`SphereCollisions.lean:32` extends equality on the unit sphere to the
whole Euclidean space using degree-eight homogeneity, treating zero
separately. The metric equivalence then transports this to VecR.
Consequently `clockCollision_iff_sphereProfiles` (`:73`) identifies the
actual counted relation with pointwise equality of normalized sphere
profiles. `clockCollision_iff_physicalSphereProfiles` (`:93`) proves the
same statement for k/12. Continuity and the proved full support of the
sphere measure give `clockCollision_iff_ae_sphereProfiles` (`:123`). Thus
the finite relation is also exactly equality almost everywhere of these
actual norm profiles. The final `sphere_collisions_final.log` is clean;
the earlier failed zero-case elaboration log is superseded. This does
not assert equality of phases at one fixed height, nor does it prove
large-height convergence to the collision normalization.

## Sphere measure and the clock's zero set

`SphereMeasure` uses the unit sphere in the concrete eight-dimensional
Euclidean space, with the angular measure induced from Lebesgue volume
and then normalized by its finite, nonzero total mass. Its probability
instance is proved. Rotation invariance is derived from the conical
definition and Euclidean isometry preservation of volume. The sphere
homeomorphism and its inverse are genuine restrictions of the linear
isometries, so the correlation change of variables has the correct
inverse and composition order.

`sphereFieldNorm` is exactly fieldNormPoly after unweigh, and sphereClock
is the corresponding logarithmic phase. At zero, Lean's total Real.log
defines a phase value; this is a measurable bounded extension, not an
assertion that log zero has its usual analytic meaning.

`ClockNonvanishing` closes the almost-everywhere domain obligation. Each
relevant real embedding linear form is proved nonzero by evaluation at
the transported coordinate unit. Its proper kernel has zero Lebesgue
measure; the cone of its spherical section lies in that kernel. The
conical sphere-measure formula therefore gives zero sphere measure.
The four-factor description then implies sphereFieldNorm is nonzero,
and hence positive, almost everywhere. No zero-divisor nullity hypothesis
is left as an assumption in those declarations.

## Complete physical return identity

The generic finite return identity in `NaturalReturn` is correctly
proved using measure preservation and the inverse-index permutation.
The order is R_j(R_i(y)); inverse reindexing changes the first correlation
factor without changing or cyclically rotating the second one.

The normalized sum uses 1/sqrt(r), so its integrated squared modulus has
the double-sum factor 1/r. `ShellIndex n` is the subtype of the complete
canonical shell, and `shellRotation_inverse` uses the proved octavian
conjugation permutation. Therefore the actual-shell specialization
concerns the intended complete shell and the actual sphereClock, rather
than an abstract family left uninstantiated.

The final physical endpoint in `NaturalReturn.lean` is the nested
product `(j/12) ⋆ ((i/12) ⋆ y)` with the stated parentheses, for both
i and j in the same complete norm-n shell. `physicalEndpoint_eq_radial`
proves it equals n times the corresponding two normalized rotations.
No associativity is assumed. The degree-eight norm polynomial therefore
contributes n^8, and the clock exponent -it/8 gives exactly
`exp(-it*log n)`. There is no residual factor of 12 or 144.

`physicalEndpoint_ae_ne_zero` transports the already proved spherical
null-set result through the two measure-preserving rotations and the
nonzero radial factor. The denominator is nonzero almost everywhere by
`sphereFieldNorm_ae_ne_zero`. Hence `coordinatePhase_div_eq_normRatio`
applies on a proved common set of full measure. The subsequent
`fullNormRatioReturn_eq_fullShellReturn` handles the literal logarithm of
the norm ratio by equality almost everywhere; it does not silently use
logarithm subtraction on its zero set.

The final `fullNormRatioReturn_eq` has precisely the intended semantics:
for every natural n at least 1 and every real t, the literal norm-ratio
clock, summed over every ordered shell pair with normalization 1/r_n and
integrated against the concrete probability sphere measure, equals
`exp(-it*log n)` times `shellAmplitude n hn t`. This amplitude is the
integrated squared modulus of the actual complete-shell operator with
normalization 1/sqrt(r_n); it is not a free parameter, an assumed estimate,
or a reader chosen to encode the answer. The inverse-index step is proved
from actual octavian conjugation and the original shell.

The additional `shellOperator_normSq_integrable` proves the defining
nonnegative amplitude integrand is integrable, using the finite sum of
unit-modulus clocks and the concrete probability measure.
`fullNormRatioReturn_zero` and `shellAmplitude_zero` give the independent
normalization check at t=0: both equal r_n, not 0 or 1. The former uses
the already proved nonempty complete shell and applies even at n=0;
the latter retains n at least 1 because normalized rotations need it.
`fullNormRatioPath_integrable` also proves every literal return integrand
is integrable, by continuity of the nested linear endpoint, measurability
of the totalized norm ratio, and its unit-modulus exponential. Thus the
integral endpoints are not artifacts of the integral's default value for
nonintegrable functions. The final `natural_return_check.log` is clean
and reports only `propext`, `Classical.choice`, and `Quot.sound` for all
nine printed endpoints. The earlier integrability elaboration error has
been repaired in the final source and log.

`shellAmplitude_nonneg` proves nonnegativity. Strict positivity, division
by that amplitude, a uniform large-height estimate, and signed prime
cancellation remain separate claims and are not consequences of this
identity or of nonnegativity.

## Actual Mangoldt-weighted endpoint

`OriginalDeterministicTransfer.lean` was compared byte-for-byte with
`novel-V114-signed-return-2026-10-29/DeterministicTransfer.lean`; they agree.
Its gate weight is exactly vonMangoldt(n) times n^(-1/2) times
`1-log(n)/log(X)`, with n ranging over every integer from 2 to floor(X).
The prime-power terms have not been dropped or replaced by a prime-only
model. Positivity of this weight on the stated range is proved there.

`actualReturnGate` (`ActualGate.lean:22`) uses the literal
physical norm-ratio return and the fixed, independently defined collision
normalization. It does not divide by the unknown shell amplitude. The
amplitude's totalization at n=0 is harmless because every gate index is
at least 2. `actualReturnGate_eq` (`:50`) identifies this concrete return
with the exact cosine gate weighted by the actual amplitude ratio A_n/L_n;
the real part removes the sign difference between the phase -t*log(n)
and the original cosine.

`actualReturnGate_discrepancy` (`:65`) proves the unconditional finite
bound

    |actualReturnGate - originalMangoldtGate|
      ≤ (1/2) * sum_n gateWeight(X,n) * |A_n(t)-L_n|.

The input L_n≥2 is supplied by the actual antipodal counting theorem;
the other discrepancy hypothesis is instantiated by the actual absolute
difference itself. This is a valid definition bridge and explicit bound,
not a disguised estimate of that difference. In particular, it leaves
the uniform amplitude estimate at n≤polylog(t), the resulting asymptotic
transfer, and the desired signed prime cancellation unproved. The clean
`actual_gate_final.log` reports only the standard Lean axioms for both
endpoints.

The model uses an explicitly named coordinate field-norm polynomial.
None of these statements by itself identifies an abstract cyclotomic
number field, proves an E8 shell-count formula, or proves the V114
first-source-degree claim. No substantive semantic mismatch was found in
the reviewed endpoints. This review checks the interpretation of the
Lean statements and their dependencies; it does not replace their kernel
compilation checks or independently audit the ClockAlgebra module I wrote.
