# Independent V140 semantic review

Reviewer `/root/v140_review` authored none of the frozen mathematical modules. The reviewed freeze is SHA256 `88c712172a130d2ffd8c4e9952d95f0de0678ff5613d763267325104c8441155`. Every statement and proof in the eight mathematical modules was inspected, together with the substantive actual-object suppliers. The build and complete environment audit are separate evidence in `REVIEW_VALIDATION.json`.

## Actual objects and quantifiers

`V135.InOriginalLattice v` means `∃ c : VecZ, physicalVec (latticeVec c) = v`. It uses the original `Generations.octB` basis and scale 1/12. It is not coordinatewise integer membership. `V138.normalizedConjugateOperator` is `normSq b` inverse times the literal `-fieldMul a (fieldConj (outer b v))`. `ScalarSymmetric` retains the weighted scalar-adjoint condition on this operator, and `FieldUnit a` is the full vector identity `fieldMul a (fieldConj a) = 1`. Physical norm one is not substituted for field-unit membership.

`t_actual_return_law` quantifies over arbitrary rational `s,u,w,a`, with the actual boundary equation, nonzero `u²+w²`, scalar-adjoint condition and full field unit. There is no assumed primitive basis, pivot, square root, integer outer, represented-plane input, or positive numerator. It then quantifies over all real `i,j` with `i≠0`. The missing full-profile converse is not silently supplied by these hypotheses; this is the complete return theorem within the admitted actual component. Coordinate `t=0` is unrelated to analytic height.

## Plane, factorization and normalization

`TPlane` derives the normalized factorization `(s/2) L_P L_Q` by eight literal coordinate calculations and the exact outer norm `4U`. The scalar coordinate of Q is kept. `t_forced_output` gives the plus formula `(s/2)(k q(Q)P+l q(P)octConj(Q))`. Its physical norm equality uses the actual unit equation. The complete real input plane follows from the preserved positive Gram theorem with the pair `(P,octConj(Q))`; positivity is proved from the unit product. Conjugation in the Gram reduction correctly converts that span into `span(P,Q)`. The preserved normalized-output theorem forces j; the pair theorem proves both directions.

`TRankOne` obtains the four boundary labels from the actual V138 kernel equations, then converts `2kx+yz=0` to the rank-one 2×2 equation. The reused rank-one proof handles all four pivots and zero entries. Full unit normalization rules out zero factors only, not an individual zero label. The same-field statements specialize to rational labels. The rational coefficient recovery chooses the first available nonzero coordinate separately on the disjoint P and Q supports. The nonzero rational rescaling theorem preserves multiplier, input and output without a sign quotient.

`TNormalization` takes primitive integer labels from rational contents using the existing Bezout normalization, with nonzero signed scales. It derives `F,G>0`, `c²FG=1` and a signed reduced `N/d=cF`, `N≠0,d>0`, with `Fd²=GN²`. All of this is a conclusion of the actual input assumptions. Rational casts preserve the actual quaternion, multiplier and pointwise operator. `TPrimitiveReturn` changes coordinates in the exhaustive real pair theorem; its reciprocal swap is `k/r P0+r l octConj(Q0)`, with `r=N/d`, and has no additional plane hypothesis.

## Original lattice and arithmetic

`TLattice` explicitly inverts octB/12 on `(a,0,0,b,0,0,c,d)`. The four tests are `2a,6b,-a-16b+c,d-15b` integer. The constructive reverse direction supplies all eight original coefficients, including `-4B` in coordinate five. Rewriting to `(a,x/3,y−2x/3,d)` gives `2a,2x,y−a,d−x` integer. Reflection of coordinate seven preserves the complete slice lattice and therefore justifies using the positive Q swap to test conjugated output membership.

For primitive P0 and Q0, Bezout forces `2l,2k` integer, not `l,k` integer. Cross parity is exactly `2∣MC−LB` and `2∣LD−MA`. The finite parity proof excludes mixed half parities by primitive-axis gcd one; half-odd points occur exactly when `A≡D,C≡B` modulo two. No admissible half-integral points are lost.

`TArithmetic` shows that neither primitive norm is divisible by four. The reduced balance then forces N and d odd. Modulo eight distinguishes precisely `(A,C,B,D)=(1,0,0,1)` or `(1,1,1,0)` modulo two, hence glue iff F even. This is conditional on the derived unit balance, not a claim that arbitrary primitive axes are admitted. The existing exact reduced-balance lcm theorem yields `Fd²=GN²=lcm(F,G)`. It also gives lcm congruent to two modulo four in the glued branch and odd otherwise.

`TGluedMesh` treats arbitrary real coordinates, applying the signed denominator Bezout lemma to both input and output. In the glued case, `M=da,L=Nb` with equal parities gives the reversible integer change `a=m+n,b=m−n`. The final definitions select `l=dm,k=Nn` when F odd, and `l=d(m+n)/2,k=N(m−n)/2` when F even. The sign of N is never discarded. Coordinate label uniqueness is proved for fixed nonzero N,d. The norm is exactly H times `m²+n²`; H is lcm or half-lcm. `t_minimum_coefficient_odd_integer` proves integrality and oddness of H explicitly, including the half-lcm case.

## Completion and intrinsic minimum

`TReturn` composes exhaustive represented-pair coverage and exact two-sided lattice membership. Both output and input norm laws are proved. `t_primitive_return_minimum` supplies the actual `(m,n)=(1,0)` witness, proves its nonzero norm, and bounds every nonzero actual lattice pair by the integer sum-of-squares lower bound. Its predicate is the preserved `V139.IsReturnMinimum`, whose quantifiers range over the operator's entire original-lattice return set. The existing `return_minimum_unique` makes H intrinsic independently of chosen primitive labels. `t_actual_return_law` transports that predicate to the actual normalized operator pointwise.

Odd H and fixed-coordinate label uniqueness are proved supplementary declarations; the final endpoint does not syntactically bundle them in its existential conjunction. Their hypotheses follow from its primitive labels. No claim is made that the integer primitive labels themselves are canonical. The explicit count of four minimizers, lattice index and joint-primitivity are not named Lean results here.

## Paper and release wording

`paper_check.json` records a separate PASS after read-only replay and independent actual-table symbolic checks. The universal parity/mesh paper proof is sound. The determinant calculation excludes rational invertible norm similarities of the entire four-dimensional carriers only: `54 det(T)²=108ρ⁴` would make two a rational square. It does not exclude plane-dependent or nonlinear transports. The index is `d|N|` in either branch because both relevant covolumes acquire the same factor 1/2 in the glued case. Joint coefficient content is gcd(m,n): dividing both vectors by an integer preserves the normalized represented-pair equation, and membership is equivalent to divisibility of both unique mesh labels. This says nothing about individual vector primitivity.

REPORT's formulas agree with the Lean definitions and supplemental odd-minimum theorem. Its regression norm three and prior norm six are exact external witnesses. NEXT_TARGET's generic formulas match V138 `fullIn/fullOut` and retain octConj of `−s e0+t e4` in the forced output. That generic primitive lattice problem remains open. Full-profile converse, complete original-weight coverage, uniform transfer, signed every-height control and exact growing-height RH implication remain separate and unproved by this release.
