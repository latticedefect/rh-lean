# Independent semantic review of V120 root and fiber modules

Reviewer: `/root/desert_signed_discovery`. Read-only review of the frozen
sources below. I did not author these modules. This review checks intended
objects and proof scope; root's independent fresh build/audit supplies kernel
and dependency evidence. No new build is claimed by this review.

| Source | SHA256 |
|---|---|
| RootFibers.lean | aa20967e40e16c2cbe1895305b5f25897a11cfdcd43db11a754d00253c2b7ce8 |
| RootBilinear.lean | 453ca8781b2e40f4da0465af81df78bffdc44de568ad2206546b9fc8758b9052 |
| ResidueAlgebra.lean | fe2b3919e5b1f851fcfd73c1da1a6357592caaf518030019803760aa51fdbb39 |
| ActualPartialAverage.lean | 88298380f24d23d4cf770ea7acce5356d1c41e1f49020818f983eda5d2125a64 |
| OriginalRootPower.lean | ba748fe3fba2d6a99daaf66b6db015def83d9aef672fd11a8f9626c9984ab68d |

## Scope accepted

`RootFibers` defines kernels from actual natural prime exponents. Its hypotheses
require D to consist of primes where positivity and unique factorization need
that fact. `residueFiber_iff` starts from actual divisibility/residue conditions
and constructs the positive integer m; it does not assume the desired
factorization. `residueFiber_unique` uses positive kernel cancellation and
injectivity of natural d-th powers for d>0. Positivity of n and m is explicit,
avoiding the exceptional factorization of zero.

`partial_root_fiber` preserves the exact set of integers, not just its count.
The division condition m^d≤N/q_r is equivalent to q_r*m^d≤N because q_r>0.
The additional m≤N range restriction loses nothing: m≤m^d≤q_r*m^d≤N for
positive d and m. Empty cutoffs and degree1 are included. The reindexed
complex-power theorem retains the kernel and shortened sum separately, and
`partial_root_family_scaled` sets the exponent to s/d so that the inner sum
has exponent exactly s. The critical-clock theorem has kernel height t/d and
inner height t; it does not replace one by the other.

`ActualPartialAverage` supplies the missing semantic link between a filtered
definition and averaging actual outside-prime choices. Outside primes only
need to be enumerated through N because any nonzero exponent of positive
n≤N belongs to a prime≤N. Its main theorem permits arbitrary coefficients b,
so no prime-power term or externally chosen arithmetic coefficient is silently
discarded beyond the explicitly stated outside-divisibility filter. The sum
is unnormalized and its factor is d to the number of outside choices. A later
normalized average must divide by that factor. No normalization is hidden.

`RootBilinear` proves finite character orthogonality and pairs residues r,-r
in the bilinear average. The complement is an actual least nonnegative
residue; its involution and exponent-sum identity are proved. At d=2 this
reduces to self-pairing; above2 it generally does not. The identity applies
to arbitrary complex arrays, so by itself it cannot give an arithmetic bound.

`ResidueAlgebra` proves actual integer carries and complement support products.
Its mixed-radix identity retains both lower and upper digits, with no averaging
away of the branch. `partial_root_family_bilinear` then uses actual partial
families, each exact shortened cut and the full support clock. It is the
**unshifted** square-family sum. The discovery report's one-step shifted
correlation has an additional color factor and is a separate paper identity;
the two should not be conflated.

`OriginalRootPower` contains the stated legacy character/power infrastructure.
Its all-degree full average is prior work. Source extraction provenance is
owned by the release manifest and was not replaced by a new novelty claim.

## Boundary and review conclusion

No hidden signed-bound premise occurs in these structural endpoints. None of
them supplies a same-height quantitative inequality, the original tapered
Mangoldt bound, or an RH implication. The exponent/cut links are exact; the
remaining difficulty is quantitative control of the particular arithmetic
coefficients, not missing sign algebra. Root degree16 or24 does not identify a
field conductor or lattice dimension without a further theorem.

Accepted for their stated structural scope, subject to the fresh default-limit
build, standard-axiom audit and final unchanged-source checks. No mathematical
correction requested in the reviewed source versions.
