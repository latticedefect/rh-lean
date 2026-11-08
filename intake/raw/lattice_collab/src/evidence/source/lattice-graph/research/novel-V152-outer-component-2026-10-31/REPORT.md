# V152 — an outer component beyond the balanced family

The selected new component uses the identity Galois branch and the original
physical coordinates, octavian product, field product and weighted inner product.
Let q=normSq, h=e4, outer(b,v)=b⋆(h⋆(bar(b)⋆v)), and
B(v)=−q(b)⁻¹ fieldMul(a,outer(b,v)). Field multiplication and octavian
multiplication remain distinct.

The universal fixed-e6 detector is

    M_e6 outer(b)+outer(b) M_e6 is scalar
      iff b4=0 or (b1=b3=b5=b6=b7=0).

It is valid over every characteristic-zero field, including b=0. No balanced
premise occurs. The second locus is the full coordinate slice {0,2,4}; the
first is a full seven-coordinate hyperplane. Its proof retains the exact
scalar −12(b0 b2+b4 b6).

On the specified part of the hyperplane, put

    alpha=b0²−2b1²−3b2²−6b3²−2b5²−3b6²−6b7²,
    U=b1²+b3²+b5²+b6².

For b4=0, b0≠0, b2≠0, alpha≠0, U≠0 and q(b)≠0, the complete identity-branch
scalar-adjoint kernel, starting with an arbitrary eight-coordinate multiplier, is

    a=x e0+y e6.

Its full field-unit equation is exactly x²+3y²=1. The weighted symmetric part
of the normalized literal operator is

    <Bv,z>+<v,Bz>=[12 y b0 b2/q(b)]<v,z>.

These are universal field statements, hence apply to rational and real labels.
Over those intended fields b0≠0 also implies q(b)>0. No individual transverse
coordinate is divided out. The elimination removes all six other multiplier
coordinates using explicit operator coefficient identities, not sampled ranks.
The rational example b=(1,1,1,0,0,0,0,0), a=(e0+e6)/2 lies outside the older
balanced {0,1,4,5} family: q=6, alpha=−4, U=1, and the displayed scalar is1.

[ExtraSix](formalization/ExtraSix.lean) proves the detector and actual weighted
adjoints. [OuterKernel](formalization/OuterKernel.lean) proves complete multiplier
and unit classification on the stated stratum. [OuterWitness](formalization/OuterWitness.lean)
certifies the nonempty rational example, its exclusion from the old balanced
family and its exact symmetric scalar. The separately labeled
[discovery](discovery/DISCOVERY.md) records exact polynomial certificates and
stronger boundary equations; those boundary equations are not promoted by the
generic Lean theorem.

Completion requires the source-matched fresh build and exhaustive axiom audit
in [AUTHOR_VALIDATION.json](formalization/AUTHOR_VALIDATION.json), independent
semantic/build/provenance review in [review/REVIEW.md](review/REVIEW.md), and
immutable [VALIDATION.json](VALIDATION.json). Recheck with
`python3 verify.py --check-only`. Calculations guide discovery; they supply no
Lean premise.

Only the identity branch is classified on the stated stratum. Alpha=0, U=0,
b0=0 and b2=0 are not silently omitted from the larger problem. In particular,
V144's enlarged balanced boundary kernels remain preserved. The other seven
Galois branches and the rest of the outer space remain separate. The existence
of a field unit with scalar-adjoint B does not yet imply actual equal-norm
ordered octavian factors, original-lattice membership or shell realization.
Complete source multiplicities and original weights, uniform H−G transfer,
independent signed control and the exact growing-height RH implication remain
open. See [NEXT_TARGET](NEXT_TARGET.md) and the [map](../rh-coordination/RH_PROOF_MAP.md).
