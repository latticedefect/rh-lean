# V115: the actual octavian return, now in Lean

The complete-shell natural return has an unconditional Lean proof for the
project's original coordinate multiplication and field-norm clock. Its
definitions, measure, physical scaling and zero-set obligations are part
of the proof. The uniform large-height amplitude estimate and the signed
desert bound remain open formalization/discovery obligations.

This follows the owner's requirement that completed mathematical results
have full Lean proofs. No statistics, sampled inference or externally
supplied shell counts establish the claims below. No web survey was used.

## The proved return

Let S_n be the complete octavian shell of physical norm n and r_n its
cardinality. The stored lattice vector k represents the physical vector
x=k/12. Let μ be probability measure on the unit sphere for the octavian
quadratic form, and let N be the product of the four squared embedding
moduli, written as the explicit degree-eight coordinate polynomial.
On that sphere define

\[
 g_t(y)=\exp\!\left(-\frac{it}{8}\log N(y)\right),\qquad
 B_ng_t(y)=r_n^{-1/2}\sum_{x\in S_n}g_t\!\left(\frac{x\star y}{\sqrt n}\right).
\]

For every integer n≥1 and every real t, Lean proves

\[
 \frac1{r_n}\sum_{x,z\in S_n}\int
 \exp\!\left(-\frac{it}{8}
   \log\frac{N(z\star(x\star y))}{N(y)}\right)\,d\mu(y)
 =e^{-it\log n}\,A_n(t),
 \qquad A_n(t)=\int|B_ng_t|^2\,d\mu\ge0.
\]

The declaration is `DesertOctavian.fullNormRatioReturn_eq` in
`NaturalReturn.lean`. The numerator preserves the stated parentheses. The
two octavian multiplications are not replaced by an associative product.
The per-path integrands and squared shell sum are proved integrable.
Both field-norm zero sets are null, so the totalized logarithm does not
change the integral's intended meaning. At height zero both the return
and A_n are proved equal to r_n, checking the double-sum normalization 1/r_n.

This is the explicit coordinate norm, proved to factor into the four
embedding moduli. An identification with an abstract `NumberField.norm`
construction is not asserted or needed by these coordinate statements.

## Dependencies closed for the actual objects

| Full claim | Lean endpoint |
|---|---|
| Canonical shell membership is exactly original-basis lattice membership and norm n; no vectors are omitted by the finite box. | `mem_shell` in OctavianLattice.lean |
| Every natural norm has a nonempty shell. | `shell_nonempty` in OctavianLattice.lean |
| For n≥1, r_n≤25⁸n⁴. | `shell_card_quartic_bound` in ShellGrowth.lean |
| Physical lifts k/12 have norm n; normalization removes the storage scale from rotations. | `physicalVec_norm_shell`, `physicalVec_clockRotation` in PhysicalLifts.lean |
| Normalized left multiplication is an actual sphere isometry and preserves μ. | `clockRotation` in ClockGeometry.lean; `sphereRotation_measurePreserving` in SphereMeasure.lean |
| N is positive μ-almost everywhere. | `sphereFieldNorm_ae_pos` in ClockNonvanishing.lean |
| The counted collision relation is exactly equality of the physical sphere norm profiles; pointwise and almost-everywhere equality agree. | `clockCollision_iff_physicalSphereProfiles`, `clockCollision_iff_ae_sphereProfiles` in SphereCollisions.lean |
| L_n, the number of ordered colliding shell pairs divided by r_n, is at least 2. | `collisionNormalization_two_le` in CollisionNormalization.lean |

The shell bound uses the exact integer radius floor(sqrt(144n)), not the
E8 theta formula. Nonemptiness uses explicit vectors in the original
basis and Mathlib's four-square theorem. The conjugation permutation of
the complete shell supplies the inverse reindexing in the return proof.

## Exact connection to the original weighted observable

With the unchanged weight

\[
 w_X(n)=\Lambda(n)n^{-1/2}
   \left(1-\frac{\log n}{\log X}\right),
\]

`ActualGate.lean` identifies the real part of the weighted physical
returns divided by L_n with the finite sum

\[
 H_X(t)=\sum_{2\le n\le\lfloor X\rfloor}
 w_X(n)\frac{A_n(t)}{L_n}\cos(t\log n).
\]

Every integer in the range is retained, so prime powers keep their
original Mangoldt weights. The accompanying finite error bound leaves
the actual discrepancies |A_n(t)−L_n| explicit. It supplies no estimate
that makes them small.

## What is still required

The next main step is to prove a quantitative oscillatory estimate for
distinct actual clock profiles, uniformly across the growing shells.
That requires the coefficient-separation argument, a quantitative
polynomial sublevel estimate, and integration by parts with a cutoff
near the logarithmic zeros. Almost-everywhere nonvanishing, proved here,
does not supply the needed quantitative small-set bound.

The reviewed paper route would give a pair error of order
(n¹⁶/|t|)^(1/421). Together with the newly proved quartic shell bound this
would give the weaker amplitude exponent 1700/421 and gate exponent
3821/842. These analytic estimates are **not** V115 Lean theorems.
Their polylogarithmic uniform consequence is likewise still unfinished.

The signed upper bound at a single height remains a separate discovery
problem. The return identity, its positivity and the exact weighted
representation do not bound that sum. Strict positivity at every height,
the exact E8 shell count, the degree-32 source provenance and a full
G-to-RH dependency audit are not completed by this bundle.

## Validation and preservation

`check-all.sh` rebuilds the complete local module graph and audits the
axioms of its named declarations. `VALIDATION.json` records the exact
sources and final build. Independent semantic reviews are in
`REVIEW-model.md` and `REVIEW-algebra.md`.

The imported original octavian source and V114 transfer source are exact
copies, with their original files preserved. Prior V113/V114 manifests
are checked again. The sources use no admitted proofs, custom axioms,
native decision oracle or raised Lean limits. Failed development logs
are retained separately and are not final verification evidence.
