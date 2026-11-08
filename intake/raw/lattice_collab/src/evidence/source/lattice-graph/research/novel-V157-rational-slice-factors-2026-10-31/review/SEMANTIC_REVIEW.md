# V157 independent semantic review

Reviewer: `/root/v157_review`, a fresh nonauthor. The assigned source was the
planned packet SHA256
`5fbeb099a2c020cad17e70b1355db71bf3cc3c05699fc5460e426bb7c34e3386`,
now preserved as `TASK_PACKET.json`. Only this review directory was written.
No mathematical source, prior release, canonical map or runtime packet was edited.

## Exact intended objects and endpoint

The three mathematical modules are `RationalConic`, `SliceFactors` and
`FactorAdmission`. The complete endpoint takes arbitrary `b a : VecQ`,
`V156.SliceOuter b`, `b 4 ≠ 0`, actual identity-branch `ScalarSymmetric`, and
full `FieldUnit a`. `SliceOuter` means the original coordinates 1,3,5,6,7
vanish, leaving `(s,0,r,0,t,0,0,0)`. It does not initially restrict a.
`FieldUnit` is the vector identity `fieldMul a (fieldConj a)=1`;
`ScalarSymmetric T` is the bilinear identity for `T+T*`, not `T=cI`.

The physical norm has diagonal `(1,2,3,6,1,2,3,6)`. Literal `star`, `fieldMul`
and this norm match the preserved original PB tables; the two multiplications
are distinct. `outer b v` is `b⋆(e4⋆(bar(b)⋆v))` with these parentheses.
`admissionOperator b a true true true` is exactly
`B(v)=-fieldMul a (outer b v)/q(b)`, via the reviewed V152 identity.
The endpoint preserves this actual inverse-outer operator. No abstract operator
identification, numerical rank or external symbolic certificate is a premise.

## Rational arithmetic and every zero stratum

V156 `actual_slice_fieldUnit_iff` supplies `PureSupport a`,
`a7*r*s=0`, norm one and `a0*a1+3*a6*a7=0`. It retains arbitrary initial full8
multipliers. The new rational conic proof clears both denominators and uses
integer strong descent on `natAbs z`: a solution to
`2*x^2+3*k*y^2=z^2`, k=1 or 2, has all three coordinates divisible by 3.
After division its nonzero denominator has strictly smaller absolute value.
The resulting exclusions `2*x^2+3*y^2≠1` and `2*x^2+6*y^2≠1` are formalizations
of the prior V134 arithmetic argument, not newly discovered conics.

If a0=0, the full unit cross equation gives a6*a7=0; either conic exclusion
contradicts norm one. Thus every rational admitted unit has a0≠0. Multiplying
the cross equation by r*s and using r*s*a7=0 then gives r*s*a1=0 by cancelling
only a0. Neither s nor r is cancelled. The generic support corollary explicitly
assumes r*s≠0 but the actual endpoints do not invoke that restriction.

Consequently s=0, r=0, their intersection, a1/a6/a7=0 and all compatible
intersections remain included. The proof never divides by alpha, beta, gamma,
s or r. t≠0 is the assigned slice boundary, and q(b)>0 is derived from it.
The rational scope matters: the rational conic exclusions are not silently
asserted for arbitrary real units.

## Actual product, positivity and normalization

Set Q=q(b), alpha=s²+t²−3r², delta=alpha²+12r²t²,
beta=2rt*a0−alpha*a6, gamma=alpha*a0+6rt*a6 and
N=delta*(a0²+3a6²). The explicit F is `(0,0,beta,0,gamma,0,0,0)` and P is
the actual source's polynomial vector, with scalar coordinate −N.

Eight coordinate proofs establish `X L_bar(F)=L_P` for
`X=-M_a outer`. Each is a polynomial combination of the explicit constraints
`a0*a1+3a6*a7`, `rs*a1`, `rs*a7`; the complete vector theorem quantifies every
input v. The left-conjugate identity yields the literal ordered equation
`L_P L_F=N X`. The field normalization then proves `B=(Q*N)^(-1)L_P L_F`.
It neither reassociates an octavian product nor reverses the factor order.

The ring identities give q(F)=N, q(P)=Q²*N*q(a), and the signed mixed inner
product `6rs*a6*N`. The Gram determinant is
`N²*(Q²*q(a)−36r²s²*a6²)`. Under q(a)=1 the remaining factor equals
`delta+12r²s²*(a0²+2a1²+6a7²)`. With t≠0, delta>0: for r=0 its first square
is positive; for r≠0 the 12r²t² term is positive. Hence N>0 and Gram>0 without
an extra positive-Gram premise. F and P/Q have the same positive norm N.
`actual_slice_equal_norm_witness` establishes their representation on **every
real input**, with rational b,a and rational factor coefficients.

## Complete rational directions and scalar cases

`V144.scaled_product_pair_iff` is an existing universal theorem for real p,q,i,j,
nonzero scale, positive Gram and i≠0. Its proof reuses V133's defect/Gram plane
law. V157 proves every required hypothesis for its actual P,F before applying
it, giving forced output and the real plane `span_R(bar(P),F)`.

The private `rational_plane_iff` proves genuine descent: the first coordinate
recovers `l=i0/p0`, and the physical inner product recovers
`k=(<f,i>−l<f,p>)/q(f)`. Here p=bar(P) has p0=−N≠0, F0=0 and q(F)=N≠0.
Thus both coefficients are rational, without any extension-field assumption.
The cast and injectivity lemmas identify the forced output with actual rational
`B(bar(i))`. The endpoint `actual_slice_pairs_iff` covers every rational i≠0,j
and equality on every real input, in both directions. The norm theorem derives
equal positive norms for every represented pair, not only the explicit witness.

No Gram-zero case was silently dropped: Gram positivity was proved for all
admitted inputs in this scope. Independently, `actual_slice_not_scalar` excludes
every real c. Apply B=cI to bar(F): the input scalar coordinate is zero, whereas
`B(bar(F))=P/Q` has scalar coordinate −N/Q≠0. This includes +I and −I.

## Scope and provenance disposition

The frozen report matches these declarations. The discovery replay is exact
external evidence from all-variable polynomials; its rational deductions were
paper guidance and are now separately covered by the Lean endpoints. Its parser
reads the original PB tables and consumes all64 terms in each multiplication
without executing an earlier writer. The independent replay uses unchanged
`replay.py` **and** `model.py` at the same directory depth; both JSON outputs
match the discovery freeze byte for byte.

The historical audit remains a bounded source comparison, not a novelty proof.
Its29source hashes,35exact byte excerpts and3inventory comparisons are checked.
The live DIRECTORY_INDEX is mutable navigation owned by root, so its audited
bytes are preserved as `history-directory-index.md` and used in that provenance
check; the live index is excluded from the frozen reviewed inputs. No historical
research audit was rerun. The earlier arithmetic wrapper is similarly checked
against its explicitly preserved original bytes; the later integration wrapper
has its own author freeze and19read-only dependency mounts.

The result completes rational factor realization and directions for the specified
identity slice. It does not cover b4=0, remaining outer/Galois components,
original physical-lattice membership, prescribed shells, multiplicities, weights,
uniform actual-height transfer, the independent signed every-height estimate,
or the exact moving-height RH implication. The existing actual-height connection
is preserved. The mandatory next task is dependency-map/history reconciliation
after release; this review launches no successor.
