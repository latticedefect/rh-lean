# V183 actual composite arithmetic coefficient separation

**Lean candidate: final author build passes; independent review pending.**

The coherent unit consists of `CompositeSeparation.lean` and the inseparable
`CompositeMetric.lean` supplier. For every positive natural outer shell m and
return shell n, actual b : ShellIndex m and ordered i,j : ShellIndex n, failure
of the independently defined whole-sphere V158.outerProfileMatch supplies a
coordinate r and monomial exponent d with

    (6^16 * (12^4 * (m : Real) * (n : Real))^8)^(-1)
      <= |coeff d (V181.compositeCrossGradient
           (physicalVec b) (physicalVec i) (physicalVec j) r)|.

This is `actual_orthonormal_coefficient_separation`. The positive lower bound
is independent of b,i,j at fixed m,n. The PB-coordinate theorem
`actual_physical_coefficient_separation` has the stronger bound D^(-1), where
D = (12^4*m*n)^8. Positivity of both the vector denominator and D is proved
under m,n >= 1.

The raw objects are independently defined over the integers. `rawCompositeMap`
is literally star j (star i (V134.outer b v)); V134.outer is star b (star h
(star (octConj b) v)), with the original integral h at coordinate 4. The raw
input polynomial Q_Z is fieldNormPoly(X), without a normalizing factor. The
raw composite P_Z applies the same field norm to the literal composition at
constant integer b,i,j and the polynomial coordinate vector X. The raw
cross-gradient is oriented C_Z = P_Z*dQ_Z - Q_Z*dP_Z.

`rawCompositeMap_map`, integer evaluations, real cast evaluations and
`rawCompositeMap_castZ` establish the exact algebraic interpretation using
ring homomorphisms. They avoid expansion of the full composite degree-eight
polynomial. `collisionLinear_physical_integer_form` proves the actual vector
identity

    collisionLinear (physicalVec b) (physicalVec i) (physicalVec j) v
      = (12^4*m*n)^(-1) • rawCompositeMap (castZ b) (castZ i) (castZ j) v.

The proof unfolds the existing collision operator, substitutes its exact
physical shell norms, and extracts four factors 1/12: two occurrences of b,
one of i, and one of j. Both inverse norm factors remain, contributing m^(-1)
and n^(-1). Factor order and the literal return-after-outer composition are
unchanged. Taking the degree-eight field norm derives D, rather than assuming
an exponent or transferring the earlier single-pair denominator.

`inputPolynomial_integer_form` and `compositePolynomial_integer_form` identify
the unchanged V180 PB polynomials with map(Q_Z) and D^(-1)*map(P_Z). Thus
`physicalCrossGradient_integer_form` proves exactly one common denominator:
C_PB = D^(-1)*map(C_Z). The input is unnormalized, so there is no second D.
Both polynomial and coefficient identities are explicit. A nonzero integer
coefficient has absolute value at least one, proving the PB coefficient gap.
The V182 exact whole-sphere complement supplies a nonzero actual component,
which then supplies a nonzero raw coefficient.

`CompositeMetric.lean` defines the PB cross-gradient from unchanged V180
polynomials. Their degree-eight homogeneity proves its degree-fifteen
homogeneity and total-degree bound. The generic diagonal partial derivative
law proves the exact covector transformation

    C_orth,r = C(clockCoordinateScale r) * diagonalScale(C_PB,r).

The corresponding coefficient law retains both the covector scale and the
monomial's product of coordinate scales. The existing positive lower bound
clockCoordinateScale >= 1/6, the monomial lower law and degree fifteen yield
loss at most 6^16: fifteen variable factors plus one covector factor. The main
module also states the exact orthonormal coefficient formula directly in terms
of the integral raw coefficient and D. No old single-pair coefficient-gap
endpoint is used.

The final fresh eight-target build passes: original frozen V177
OuterCorrelation, V179 CompositePhase, V180 CompositePolynomial, V181
CompositeDifferential and V182 CompositeRigidity, followed by both new modules
and Audit. All seven mathematical logs are empty. All 251 unchanged upstream
source/object/log identities and seventeen immutable input pins are checked;
the historical NEXT_TASK pin is retained as navigation evidence and excluded
from compiler input enforcement. Prior source/release records are unchanged.

The exhaustive audit selects every environment constant by either new defining
module, including generated/private and imported-name-generated constants,
without filtering by namespace. It covers 46 constants: CompositeMetric has
7 source-public and 1 generated; CompositeSeparation has 28 source-public and
10 generated. There are no source-private helpers. Only propext,
Classical.choice and Quot.sound occur transitively. No admitted facts, custom
axioms, native shortcuts or raised resource limits occur.

The offline pinned Docker route uses Lean 4.28.0, checked Mathlib/package
revisions, network disabled, repository sources read-only, fresh writable
output, and default Lean limits. Full commands, environment, package heads,
source/object/log hashes and declaration classification are in evidence/.
Concise development diagnostics explain elaboration corrections and launch
failures; transient development programs and objects are excluded from freeze.

Source SHA-256:

- CompositeSeparation: `90202a5f0c572849aa9a43381cc04f6e31dda09c08865737f83e1d32bb7e626c`
- CompositeMetric: `81e8b60edeb8da8ca9e0b1f5d80fb45d1de8fb7599bb6e2f1fe7dec8196640c0`
- Final BUILD_RESULT: `9a54eb1fabe3bc79ea3d06f270e411c0161bc69ee2e7877add64324f7e9e1c36`

No pointwise or almost-everywhere nonvanishing, zero-set measure bound, sphere
decay, uniform cost, height bound, baseline sign or RH closure is asserted.
The preserved actual-height connection, uniform transfer, signed one-height
inequality and exact RH implication retain their prior distinct statuses.
Independent review, root integration and a focused commit with verified normal
push remain required before an analytic successor.

The metric helper and all author build sessions are complete. No live jobs or
successor tasks remain.
