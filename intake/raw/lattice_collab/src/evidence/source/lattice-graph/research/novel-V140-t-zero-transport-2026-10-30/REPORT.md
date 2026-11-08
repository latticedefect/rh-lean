# V140: parity-glued boundary returns

Status: **Lean verified**, with independent [review](review/REVIEW.md) PASS. The [release validation](VALIDATION.json) records clean default-limit builds, ten matching objects and 280 named standard-axiom audits.

The new mechanism is an exact coupling in the original octB/12 lattice. Two primitive directions can return with half-integer coefficients together. The rational unit equation determines when this extra branch exists, and it reduces the least return norm by a factor of two.

For every rational actual boundary factor b=(s,u,0,0,0,w,0,0), with s²=2(u²+w²) and u²+w²≠0, and every rational multiplier satisfying the actual scalar-adjoint and full field-unit conditions, [TReturn](formalization/TReturn.lean) derives primitive axes

    P₀=(A/3)e₃+(C−2A/3)e₆,   Q₀=B e₀+D e₇,
    F=2A²−4AC+3C²,           G=B²+6D²,

and signed coprime N,d with N≠0,d>0,Fd²=GN². All nonzero real represented pairs in the original lattice have exactly the following forms, with integer m,n:

    F odd:
      i=dm P₀+Nn Q₀,
      j=dn P₀+Nm octConj(Q₀).

    F even:
      i=d(m+n)/2 P₀+N(m−n)/2 Q₀,
      j=d(m−n)/2 P₀+N(m+n)/2 octConj(Q₀).

In both branches,

    normSq(i)=normSq(j)=H(m²+n²),
    H=lcm(F,G)       when F is odd,
    H=lcm(F,G)/2     when F is even.

H is a positive odd integer and the intrinsic attained minimum of the actual operator's entire nonzero original-lattice return set. Both signs, the signed numerator, literal factor order and every return remain indexed. The output has a plus sign and an octavian-conjugated Q₀; its scalar coordinate prevents copying the two-pure-factor formula from the previous boundary.

[TLattice](formalization/TLattice.lean) proves actual basis inversion, reflection preservation and complete primitive parity gluing. [TArithmetic](formalization/TArithmetic.lean) proves that rational unit balance forces N,d odd and exactly two axis parity types. [TGluedMesh](formalization/TGluedMesh.lean) proves both all-real coordinate meshes, their norm laws, unique coordinate labels, and odd attained minimum. The full operator, all-pivot rational factor extraction, arbitrary actual primitive normalization and complete real represented-plane theorems supply the remaining links. No integer-only outer hypothesis or assumed plane input narrows the endpoint.

The saved t=0 norm-six pair was valid but nonminimal. Its operator returns i=(e₃+e₇)/2 and j=(e₃−e₇)/2 at norm three. This exact regression illustrates the mechanism; the universal theorem follows from Lean proofs.

The [discovery argument](discovery/DISCOVERY.md) also excludes rational linear norm similarities between the entire four-coordinate carriers by determinant ratio two. That obstruction and the optional joint-primitivity/index refinements retain paper/external scope. It does not exclude family-dependent plane maps or nonlinear correspondences.

The [next target](NEXT_TARGET.md) is the generic s·t≠0 component's complete rational return arithmetic. V138 gives its represented plane and eight lattice tests, but not an invariant primitive mesh or attained minimum for arbitrary rational w. Full-profile converse and complete original-weight coverage remain separate. Coordinate t is not analytic height; physical norm is not field-norm J or an automatically identified G index.

Uniform H−G transfer, an independent signed every-height inequality and the exact moving-height implication to Mathlib RH remain open. Existing sign, subdimension and actual-height proofs are preserved; no statistics are used as proof.
