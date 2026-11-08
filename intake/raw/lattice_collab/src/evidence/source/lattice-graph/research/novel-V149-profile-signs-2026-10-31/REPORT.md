# V149 — actual profile preservation and linked signs

For every rational 8×8 matrix M preserving the original physical quadratic
form q on every rational vector, its real extension preserves the entire
fieldNormPoly on every real vector if and only if there are two fixed signs
epsilon,delta with

    cm2(T y)=epsilon*cm2(y), cm3(T y)=delta*cm3(y),
    cm6(T y)=epsilon*delta*cm6(y), for every real y.

The endpoint is `DesertOctavian.V149.rational_matrix_profile_iff` in
`formalization/ProfileSigns.lean`. Invertibility and real q-preservation are
derived from rational physical isometry; neither is an extra matrix premise.
The generic rational-preserving real-linear versions are also proved.

This formalizes the recovered V114/V132 paper criterion. It is not a claim
that the criterion was newly discovered in V149. The concrete proof uses
kernel geometry in place of the paper's polynomial factor uniqueness route.

## Mechanism

V115's actual four-modulus factorization makes the profile zero set the union
of four linear kernels. A proved finite-subspace-cover lemma, applied to an
operator and its inverse, forces exact kernel matching. Explicit coordinate
witnesses distinguish the kernels. Each modulus is exactly four times the
minimum physical squared distance to its kernel, with an explicit minimizing
vector. Thus q-preservation fixes the factor's scale.

For rational vectors, equality of one matched modulus splits into four
coefficient identities by proved rational independence of
1,sqrt2,sqrt3,sqrt2*sqrt3. Density and continuity extend the linked-sign
identities to all real inputs. The converse follows directly from the actual
fieldNormPoly formula. No statistics, sample equality, guessed factor match,
custom axiom or unproved radical independence supplies a premise.

## Evidence and boundary

The release gate requires clean fresh author and independent reviewer builds,
complete kernel-declaration and transitive axiom inventories, matching source
and object hashes, and preservation of prior sources. The resulting evidence
is `formalization/AUTHOR_VALIDATION.json`, `review/REVIEW.md`,
`review/REVIEW_VALIDATION.json` and the final `VALIDATION.json`.

This closes the full-profile/linked-quadratic-sign criterion only. The
semilinear representation T=M_a*tau remains separate, as do arbitrary-outer
coverage, original-lattice/prescribed-shell intersections, source
multiplicities and original weighted normalization. Uniform actual H−G
transfer, the independent signed every-height inequality, and the exact
growing-height implication to RH remain three open obligations.

The precise successor is in `NEXT_TARGET.md`; this release starts no
unattended successor.
