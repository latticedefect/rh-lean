# V168: original-coordinate finite projection cover

The release status belongs to VALIDATION.json and the independent review.
This run continues the exact V167 differential bound; no sampled ranks enter.

For every fixed nonzero real outer b whose normalizedOuterLinear does not
preserve fieldNormPoly on all real inputs, there is a finite cover of
V164.collisionEnvelope b by pieces E_r, each with an injective projection onto
at most four of the ORIGINAL sixteen input/output coordinates. All eight Galois
labels, the exact full-unit/profile branch conditions and zero strata remain.

The proof first selects at most finrank(T) original coordinate functionals
separating any linear subspace T of PairR. At an exact branch point, apply this
to the actual V167 derivative kernel, which has finrank at most four. Augment
the actual residual by the selected projection. Its actual strict derivative
is injective. A finite-dimensional linear left inverse and the strict inverse
function theorem give an open neighborhood on which the augmented map is
injective. The residual is zero at every point of the exact branch for b!=0;
therefore the selected original coordinates alone are injective there.

Compactness of each exact branch gives finitely many such pieces. A finite
union over all eight labels gives the whole collision envelope, with equality
rather than only containment. Empty branches and overlapping pieces are allowed.
The cardinal N, pieces E and selected axes occur before every dilation t>0:

  collisionEnvelope b = union_(r:Fin N) E_r,
  card(axes_r) <= 4,
  projection_(axes_r) is injective on {t*p : p in E_r}, for every t>0.

Dilation stability is exact scalar cancellation, using the linear original
coordinate projection. It does not introduce a rotated basis or a new choice
of pieces at each shell. Injectivity gives at most one point in each coordinate
fiber on each piece; pieces need not be disjoint.

No manifold assertion or equality of the V167 residual zero set with the branch
is used. This is an existence theorem for each fixed outer, not a computable
chart list or a bound on N uniform over varying outers. V164 already supplies
raw ordered-pair containment in 12*sqrt(n) times this fixed envelope. Integer
counting must still combine this cover with the original lattice and coordinate
bounds. Shell lower bounds, original-weight signed residual estimates, baseline
certification, height remainder and all three RH duties remain separate and
open. Actual-height ascent and the V159 baseline/residual identity are retained.
