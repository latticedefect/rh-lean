# Twisting, hopping and the current global transfer boundary

20 September 2026. Continuation of Tom Blackburn's RH programme. The Lean
adapters and numerical diagnostics below were prepared with assistant support.
RH is not proved by this checkpoint.

## Accepted connections

`HouseholderHorizonLift.normalized_householder_trace_eq_covariance_add_error`
now joins the explicit fixed linear Householder map to the actual complete
V-to-T Hecke trace. Its mass term is half the finite horizon covariance under
the existing `1/sqrt(2)` convention. Every cross-tooth class-error term is
retained. This is the finite adapter equation from the horizon transfer audit,
not a proof that its moving class remainder vanishes.

`CoherentHouseholderSplit` extracts the inverse-amplitude construction already
inside `OctantTowerNull.exists_null_direction` and applies it to that concrete
map. If d is the intended raw coherent coefficient, it uses

    c(n) = d(n)/(a_plus(log(P/n)) + a_minus(log(P/n))).

The complete coherent wave is exactly d; the difference wave has coefficient
`tanh(log(P/n)/4)*d(n)`. This includes all V-to-T prime-power subtractions.
After separate photon projection, the orientation energy is exactly half the
coherent trace square plus half the difference trace square.

`ClippedGlobalClose.riemannHypothesis_of_coherentHouseholder_limits` now uses
this corrected explicit map. It supersedes the unpreconditioned Householder
candidate as the concrete consumer in that file. The old coefficient
definitions remain available. Both all-window cofinal limits in the consumer
are still assumptions, and no inhabitant of its tower/limit data is supplied.

## Twisting and hopping on the global prime-energy branch

`HopfPhasePrimeWave.completePhaseWave_normSq_cosGram` makes the relative phase
explicit in the existing complete cell-by-log-shift wave. Each pair of teeth
contains `cos(gamma*(log m-log n))` multiplying the actual hopping amplitudes.
The new complex parallelogram lemma keeps conjugation in the Born norm.

`BrandtVEdgeTrace` now allows an arbitrary multiplier of absolute value at most
one in its class-error contraction, with the same `10800/(P-1)` rapid-tail
budget. The original untwisted theorem names and statements are preserved as
constant-one specializations.

`TwistedVEdgeTrace.twistedCuspTraceGram_tendsto_fullPrime` proves, for every
admissible window and every level-dependent real phase gamma(k), that the
normalized phase-twisted photon-free V trace Gram tends to the full Pólya
prime energy. It retains every good prime power below the outer level. The
photon term also tends to zero under arbitrary gamma(k).
The phase belongs to the V label before expanding its `T_(q^a)-T_(q^(a-2))`
subtraction. This is not a claim that separately rephasing those raw T terms
gives the same operator.

This theorem assumes a supplied cofinal `InvolutedHeckeTower`, its reciprocal
Eichler metrics, nonempty class carriers, and `EichlerTraceTower` laws. It uses
the actual rapidly decaying Pólya L2 edge coefficients. Those are different
from the moving Householder coefficients supported near n~P. The theorem
does not prove the Householder trace remainder vanishes, construct the
arithmetic tower, or supply the same-packet Pólya variance and Lévy limits.
It is a global prime-energy result under the stated tower hypotheses, not RH.

## Numerical check and its scope

Receipt `04_substrate/sage/_out/226_tolerant_horizon_energy_probe.json` now
also tests the coherent-preserving split on the same hard lower band as the
original experiment. It uses exact rational newform trace Grams checked
against literal Brandt controls, followed by floating coefficients and Pólya
quadrature. It is not the smooth-taper exhaustion in the Lean candidate.

At P=1601, the first bump's corrected orientation-energy ratio is
1.000158928 and its coherent-to-quarter-variance ratio is 0.977754098.
Nevertheless the orientation difference square is 7.07047e-5, versus an
estimated Pólya gap of 1.52353e-6 on the 1201-point quadrature. Thus closeness
of the large totals does not establish the required defect limit. Receipt
227 refines the gap estimate through 3201 points, reaching 1.63726e-6; the
finite difference square is still over 40 times that estimate. This finite
hard-band observation neither proves nor disproves the cofinal smooth limit,
and it does not test the phase-twisted L2 hopping construction.

## Verification

Direct selected-source checks passed for `HouseholderHorizonLift`,
`CoherentHouseholderSplit`, `ClippedGlobalClose`, `HopfPhasePrimeWave`,
`BrandtVEdgeTrace`, and `TwistedVEdgeTrace`, using one serialized process:

    LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 -o <cached output> <source>

All printed axioms of the accepted new declarations are contained in
`[propext, Classical.choice, Quot.sound]`. No new axiom or `sorry` was added.
The companion `September20TwistedTransferAxioms.lean` imports both branches
and checks the joined dependencies and retained untwisted consumers. That
combined check also passed with exit code 0 and only the same standard axioms.

## Reuse correction: the analytic horizon limits are already proved

Following Tom's correction that these pieces already exist, the live source
was traced through `OctantVarianceProfile`, `OctantEnergyProfile`,
`GoldenHorizonRelativeKernel`, `GoldenWeylVarianceDensity`, the canonical
packet/Wick modules, and the realization consumers. The searches also covered
the ignored `lean_clean`, `lean_rh_v428`, Chapter 14, and framework Lean trees.

The variance cutoff limit and the Lévy cutoff limit are existing theorems,
as is the moving-prime horizon quadrature. They must not be described as
missing analytic constructions. `TwistedHorizonResidual` now composes those
existing results with the twisted cusp trace into the explicit expression

    twisted cusp V trace
    + compact lower-horizon Lévy packing
    - (1/8) compact horizon pair covariance.

For each fixed positive R, this expression has a proved cofinal prime-level
limit under the same supplied tower, metric and Eichler trace hypotheses.
The resulting cutoff residual tends to `weilForm x (Phi * f)` as R tends to
infinity. Both theorems passed a direct 6144 MiB source check and print only
the standard axiom trio. No energy-match or variance-match premise was added.

This is an iterated limit. The finite covariance uses the existing symmetric
compact horizon shell, which can include indices above P; it is not silently
identified with the through-level Brandt packet. The expression contains a
subtracted covariance and has not been proved nonnegative or identified with
the positive orientation-difference square. That comparison is the remaining
sign issue on this assembled route, in addition to instantiating its supplied
arithmetic tower hypotheses.

The existing `OctantRealizationConverse.exists_polyaPairRealization` really
does build a realization, but explicitly assumes
`variance = 0 or variance/8 < polyaWeightedEnergy` as `hgap`. Its consumers
therefore do not supply an independent proof of this sign. The present
composition proves a limit and does not add another conditional RH theorem.

## The positive finite gap is an existing input

`September20ExistingPositiveGap.lean` freshly reuses and verifies
`3-2*sqrt(2) >= 1/6 > 1/8`, the associated Eichler-norm inequality under
the stated Ramanujan bound, the normalized q>=3 cusp-gap theorem, and the
complete cusp-wave class-covariance identity. The check passed at 6144 MiB;
the printed dependencies use only the standard axioms. No new gap theorem
was needed. The `norm_retention` and `energy_budget` comparisons in
`TolerantBrandtWindowTransfer` remain fields of a supplied transfer; that
consumer's finite gap is already discharged by these existing results.

## Direct Q-to-P involution attempt with conjugation retained

`ConjugateEndpointWave` constructs the concrete conjugate-linear map

    J wave(t) = T_P conjugate(wave(-t)).

It proves that J is involutive, conjugate-linear, and preserves the integrated
reciprocal-Eichler squared norm. For the existing complete phase wave, on an
even window and a seed with endpoint eigenvalue epsilon,

    J Psi_gamma = -epsilon Psi_(-gamma).

Both endpoint signs are retained. Every prime and prime-power term through P
stays inside the full sum before pairing. The ordinary norm has the
`cos(gamma*(log m-log n))` kernel; the pairing with J has the signed
`cos(gamma*(log m+log n))` kernel. This distinguishes the conjugate-linear
endpoint/time action from the earlier real linear product of reflections.

The zero-frequency check is exact: the pairing is minus epsilon times the
wave norm square. Therefore involutivity and the finite positive gap do not
automatically identify this pairing with minus Pólya variance divided by
eight. No such identification or RH conclusion was asserted. The full-energy
pairing identity in section 5 of `FRICKE_SIGNED_COMPLETION_TEST_2026-09-12.md`
remains the target; this attempt supplies a concrete operator and computes
what it actually does instead of assuming that identity.

The direct source check passed at 6144 MiB with exit code 0. All printed
declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Actual complex time and the retained positive Krein direction

Tom clarified that the involution acts in complex time. The source
`external/sphere_eversion_s6_2026_09_12/SphereEversion/Global/ComplexTimeRicciFiber.lean`
already proves the holomorphic fiber law z -> -z, exp(z) -> exp(z)^(-1), and
its Fricke projection. This is distinct from the real throat reflection t
in `ConjugateEndpointWave`; that distinction is now explicit in its header.

`verification/September20KreinComplexTime.lean` checks genuine complex z for
the spectral evolution exp(-z*lambda). In the sesquilinear reflected pairing,
the argument -conj(z) gives exactly |a|^2 for each initial mode amplitude a.
The signed packet therefore retains sum sigma_i*|a_i|^2. Separately, the
involutive clock cosh(z) I+sinh(z) J has inverse at -z; its reflected complete
wave product is A^2. At an endpoint A^2=I the signed trace reduces to tr J.

The same verification composes the existing Krein cancellation with the
unpaired photon: if U preserves A^2 and reverses J-P_photon, then
tr(J A^2)=tr(P_photon A^2)=e^2 >= 0. Thus the positive-leftover mechanism is
valid with weighted balancing. The signature count alone is not that
balancing law, and neither the actual full-wave swap U nor an RH conclusion
is asserted here. The selected check passed with only standard axioms.

`verification/September20WickKernelJoin.lean` also passes: the sum-log and
difference-log scalar kernels at Wick time give exactly the existing Weyl
density coefficient. Their doubled scalar Gram is a positive rank-one square.
The isolated difference kernel has a negative 2-by-2 witness after Wick
substitution; this does not refute the doubled construction. These scalar
checks do not identify the complete arithmetic energy with the Weyl variance.

## Global balance audit, not another finite-level test

`verification/September20GlobalBalanceAudit.lean` composes the existing exact
mass/class split and photon split for the actual twisted Pólya V-edge packet:

    finiteResidual = scalarResidual + twistedClassError - twistedPhotonGram.

Here `scalarResidual` is literally the prime-energy sum on `1 <= n < P`,
plus the existing lower-horizon radial energy, minus one eighth of the
existing horizon covariance. No Krein-positive representation is assumed.
The complete correction tends to zero for every admissible window, supplied
cofinal Eichler tower, arbitrary moving cutoff R(k), and arbitrary real phase
gamma(k). This uniformity in the cutoff concerns only the arithmetic
correction: it does not establish a simultaneous diagonal limit for the
radial and covariance quadratures.

The same audit confirms that subtracting the normalized packet photon does
not change the established fixed-cutoff limit, since that photon already
tends to zero. Consequently the retained-photon argument cannot identify a
nonzero limiting residual with this particular photon alone. This does not
exclude a different normalization, a different full carrier, or surviving
positive terms beyond the photon; those would need their own verified match
to the current residual. The existing vanishing class-error theorem does not
itself prove weighted Krein balance or positivity of the scalar main term.

The selected source check passed with exit code 0 under one serialized
6144 MiB Lean process. All three printed theorem dependencies are exactly
`[propext, Classical.choice, Quot.sound]`; no axiom or `sorry` was added.
This is a verification-only composition of existing results, not a new RH
proof or a new conditional RH consumer.
