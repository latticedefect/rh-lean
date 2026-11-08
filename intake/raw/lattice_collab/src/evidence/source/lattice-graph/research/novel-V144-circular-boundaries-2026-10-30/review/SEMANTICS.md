# Independent V144 semantic review

Verdict: PASS at the exact intended-object scope below. Reviewer `/root/v144_review`
authored none of the candidate mathematics, author validation or discovery
certificate. Frozen mathematical sources were read in full. No frozen source
was changed. The full input hashes are in `REVIEW_VALIDATION.json`.

## Objects and the two complete kernels

The basis and both products are the actual `DesertOctavian` coordinate algebra.
`ClockAlgebra.star_int_eq`, `fieldMul_int_eq` and `normSq_int_eq` identify the
integer operations with the preserved original tables. An independent expression
parser also reconstructs both complete bilinear tables and compares every
coefficient with the original source. Field multiplication and octavian `star`
have different tables and remain distinct throughout.

`normSq` is the quadratic composition norm with weights `(1,2,3,6,1,2,3,6)`.
Every `Norm` in the frozen report's formulas means **this quadratic norm**, not
its Euclidean square root. `octConj` negates coordinates 1 through 7;
`fieldConj` negates coordinates 4 through 7. `FieldUnit a` is the entire vector
equation `fieldMul a (fieldConj a) = e0`, not a scalar norm condition. The
field-norm readout J is a different object. No lattice normalization is performed.

The inherited definitions are literal:

    outer b v = b ⋆ (h ⋆ (bar(b) ⋆ v))
    rawIdentityOperator b a v = -fieldMul a (outer b v)
    identityOperator b a v = (normSq b)^(-1) • rawIdentityOperator b a v

Here `h=e4` and `b=(s,u,0,0,t,w,0,0)`. The coordinate `t` is unrelated to
analytic height. `ScalarSymmetric T` means that the weighted symmetric part of
T is a scalar multiple of the weighted inner product; it is not the assertion
that T itself is scalar. V143 `identity_scalar_iff_constraints` applies to all
balanced parameters with `U=u²+w²≠0`. Its eight explicit constraints are read
from the actual preserved source, and its skew supplier retains the zero
multiplier. V144 uses this existing equivalence rather than assuming a boundary
kernel template.

`identity_s_zero_kernel_iff` assumes a characteristic-zero field, `t²=2U`,
`t≠0` and `U≠0`, and proves the complete surviving coordinates `{0,3,4,7}`.
`identity_t_zero_kernel_iff` assumes `s²=2U`, `s≠0`, `U≠0` and proves `{0,2,4,6}`.
The two elimination pairs divide by U and the active coordinate only; zero u
or w is never excluded. Sufficiency substitutes all eight coordinates. The
real wrappers derive `U≠0` from balance and the nonzero active coordinate.
The actual admissible iff endpoints combine the exact kernel with full unit.

`boundaryS_field_product` and `boundaryT_field_product` are universal ring
identities. Their only potentially nonzero components are the scalar
`x²+y²+d(z²+k²)` and respectively the e3/e2 component `2(xz+yk)`, with d=6/3.
`boundaryS_unit_iff` and `boundaryT_unit_iff` retain both equations. The
characteristic-zero premise permits cancellation of 2; there is no assertion
over characteristic two.

## All pivots and field preservation

The private `cross_labels_iff` applies V139 `matrix_rank_one_iff` to
`(x,y;k,-z)`. That supplier was inspected: it splits on all four entries and
includes the zero matrix. Thus the labels

    (x,y,z,k) = (p0*q0, p0*q1, -p1*q1, p1*q0)

exist in the same coefficient field, even when individual labels vanish.
Substitution in the full unit gives `(p0²+d*p1²)(q0²+q1²)=1`.
`boundaryS_unit_labels` and `boundaryT_unit_labels` are field-generic, hence
specialize directly to Q as well as R. No square root or choice of a permanently
nonzero coordinate appears. The later actual-label wrappers are specifically
real, as are the complete represented-pair theorems. Rational pair arithmetic
and original-lattice return are not supplied by those wrappers.

The full-unit equation excludes the zero multiplier and zero whole factors,
without excluding any individual zero label. The real pure-extra stratum
`x=y=0` is retained. Its rational exclusion is a separately reviewed paper
argument, not an additional hypothesis of the Lean proofs.

## Literal operator, signs, imbalance and norm

Both boundaries use `Q=rightFactor u w q0 q1`, namely
`(u*q0-w*q1)e1+(u*q1+w*q0)e5`. Their other factors are
`P_S=p0*e0+p1*e7` and `P_T=p0*e4-p1*e2`. In particular the minus sign at e2
is part of the T definition. All coordinate proofs in `CircularBoundaryOperators`
unfold the actual products; they are not axiomatized matrix identities.

`boundaryS_raw` is the all-ring identity

    -M_a A_b = -2t L_P L_Q - (t²-2U) M_a L_h.

`boundaryT_raw` is

    -M_a A_b =  2s L_P L_Q - (s²-2U) M_a L_h.

The correction has the same negative sign on both boundaries and survives
before balance. It is not omitted by the external replay either. Under
balance `normSq b=2t²` or `2s²`; the normalized operator theorems therefore
give exactly `-t⁻¹ L_P L_Q` and `s⁻¹ L_P L_Q`. Nonzero active coordinates
justify these divisions. No sign is silently absorbed into another label.
The raw identities and normalized operator identities themselves do not need
the full-unit equation.

`boundaryPS_norm`, `boundaryPT_norm` and inherited `normSq_rightFactor` give
`N_P=p0²+d*p1²`, `N_Q=2U(q0²+q1²)`. Unit and balance imply
`N_P*N_Q=active²`; signed scale c satisfies `c²*N_P*N_Q=1`.
The supports give `weightedInner(P,bar(Q))=0`. Consequently the real Gram
determinant is exactly `active²>0`. `scaled_product_norm` uses multiplicativity
of the actual quadratic norm to prove the full operator is an isometry.

## Exhaustion of every real represented ordered pair

`scaled_product_pair_iff` is an independent general bridge proved using the
preserved V134 and V133 theorems. Its hypotheses are real `r≠0`,
`gram2 p (bar q)>0` and `i≠0`. V134
`normalized_representation_output` forces `j=T(bar i)`. Its
`normalized_representation_iff` rewrites the all-input equality as the exact
continuation factorization equation. Cancel r and apply V133
`factorization_iff_plane` to `(p,bar q,bar i)`. Conjugation then gives the entire
input plane, not just a constructed family.

The positive Gram suppliers discharge the bridge hypotheses for both V144
boundaries. `boundaryS_pair_iff` and `boundaryT_pair_iff` retain

    ∀v, (normSq i)^(-1) • j ⋆ (i ⋆ v) = identityOperator b a v
        iff
    ∃λ μ, i = λ bar(P)+μ Q,
           j = c[λ normSq(P) Q + μ normSq(Q) P].

The expression is the literal order `j⋆(i⋆v)` with its original parentheses.
The forced-output identities are ring identities checked coordinatewise.
`boundaryS_actual_pairs` and `boundaryT_actual_pairs` first extract one label
family from an arbitrary actual admissible a, then quantify over **every** real
i,j with `i≠0`. Thus labels do not vary opportunistically per represented pair.
The condition `i≠0` already excludes λ=μ=0; neither sign nor a coordinate axis
of the two-dimensional plane is removed. Positive Gram prevents a degenerate
full-space component. The explicit pair-norm endpoints prove
`normSq j=normSq i` using the forced output and isometry.

`boundaryS_not_scalar` and `boundaryT_not_scalar` evaluate a hypothetical scalar
operator at e0. The literal zeroth coordinate is zero, forcing the scalar to
zero. Isometry at e0 contradicts that conclusion. Combined with complete actual
labels, these prove no scalar-operator exception for any actual admissible
multiplier at either boundary. Scalar-adjointness has not been confused with
being a scalar operator.

## Separate external/paper evidence and limits

`paper_check.py` independently reconstructs source polynomials, checks every
saved elimination, product, pivot, factor, matrix-entry identity, norm and sign,
and reruns the frozen discovery replay without writing the certificate. The
paper rational obstruction is valid: for d=3m, m=1 or 2, a primitive integer
solution `d(Z²+K²)=D²` forces `D=3D1`, then
`m(Z²+K²)=3D1²`. Since m is invertible modulo 3 and the only zero sum of two
squares modulo 3 has both entries zero, 3 divides Z,K,D, a contradiction.
The nonzero rational witnesses `(5/7)e0+(2/7)e7` and
`(1/2)e0+(1/2)e6` satisfy the exact unit equations. These are illustrative,
not completeness proofs. The descent remains `paper_argument`; polynomial
replay remains `exact_external`.

There is no missing substantive premise inside the stated Lean boundary
classification: kernel/unit/Gram and representation suppliers are proved and
source-matched. The result supplies structural boundary coverage only. It
does not prove an original octB/12 lattice mesh, any attained minimum, the
rational pure-extra obstruction in Lean, full-profile converse, complete
weighted-source coverage, a signed estimate, transfer or RH. The preserved
actual-height connection is unchanged. The frozen `NEXT_TARGET.md` is a
prospective arithmetic task and was not executed by this reviewer.
