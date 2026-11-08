# V137: conjugated conic return and orientation law

**Lean verified at the scope below; independent fresh review passed.**

The noncircular field-conjugated component has an exact arithmetic orientation
law. For a primitive integer balanced outer direction

    b=(s,u,0,0,t,0,0,0),  s²+t²=2u²,  gcd(s,t)=1,

and integer conic labels

    6P²+3Q²=D²,  D>0,
    δ=gcd(3Q,2P+Q),  M=D/gcd(D,uδ),

the actual represented original-lattice pairs occur exactly at plane parameters
λ=M m, μ=M n, with m,n integers. Their common physical norm is

    2u² M²(m²+n²).

Its least positive value is exactly 2u²M², attained by actual original-lattice
input/output pairs. This is an exhaustive theorem about this specified
operator, not a finite search or a full-profile converse.

When gcd(P,Q)=1, opposite orientations Q and −Q have contents exactly 1 and 3.
The outer balance forces 3∤u while the conic forces 3|D. Consequently the two
positive meshes differ by exactly 3 and the attained minimum norms by exactly 9.
Both orientations, ordered factors and integer parameters are retained.
These conic orientations are distinct from external signed-history labels.

The actual operator bridge is proved over all real balanced nonzero outer
factors of this three-coordinate shape and all real 6x²+3y²=1:
B=M_a c_K A_b⁻¹, with the specified inverse convention and distinct field and
octavian conjugations. The proof exhausts its represented input plane, forces
the output, preserves the norm and proves literal ordered composition and
full polynomial-profile equality for every real argument.

[ConjugateSlice](formalization/ConjugateSlice.lean) proves the original octB/12
lattice conditions; [Operator](formalization/Operator.lean) proves the actual
operator/plane/composition; [ConicArithmetic](formalization/ConicArithmetic.lean)
proves the exact mesh and prime-three orientation constraint;
[ReturnLaw](formalization/ReturnLaw.lean) proves the integrated lattice theorem
and attained least norm. The mesh/minimum need no primitive conic premise;
only the orientation-ratio results add gcd(P,Q)=1.

The fresh author build uses pinned Lean 4.28.0 at default limits: 68 public,
17 private and 58 generated declarations plus 32 named upstream suppliers,
175 distinct transitive audits, using only propext, Classical.choice and
Quot.sound. All six modules build cleanly. Eighteen preserved imported
source/object pairs match the V136 release. The independent
[review](review/REVIEW.md) rebuilt all six modules with matching objects and
confirmed all 175 audits. The [release validation](VALIDATION.json) preserves
all 7,265 prior research Lean sources and accounts for six additions; the
53 Prime-language sources/build snapshots are separately preserved.

The separate [discovery report](discovery/DISCOVERY.md) extends outer/rational
normalization and derives valuation, lattice-index, joint-primitivity and mod 8
corollaries at independently reviewed paper scope. Its eight fixed cases and exact symbolic replay
are external evidence, not proofs by statistics. These broader formulations
are not promoted by the scoped Lean theorem.

[Next target](NEXT_TARGET.md): classify the conjugated multiplier/unit locus
and represented directions on the full balanced four-coordinate family,
retaining the original half-integral lattice and degenerate strata.
Nonprimitive normalization, full-profile descent, wider component coverage,
original-weight signed control, uniform H−G transfer and the exact RH implication
remain separate obligations. No RH obligation closes in this release.
