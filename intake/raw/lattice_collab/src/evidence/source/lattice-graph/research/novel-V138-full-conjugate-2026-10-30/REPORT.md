# V138: full conjugated kernel and rational admission

Status: **Lean verified at the scopes below**, with independent fresh-build
and semantic review PASS. Paper/external claims remain separately marked.

For the actual balanced factor
`b=(s,u,0,0,t,w,0,0)`, put `U=u²+w²` and require `s²+t²=2U`.
Field conjugation `c_K` negates coordinates 4–7; octavian conjugation negates
1–7. The operator is the literal `B=M_a c_K A_b⁻¹`, with the original
weighted norm and octB/12 lattice retained.

The new universal criterion, for rational labels with `s≠0` and `t≠0`, is

    ∃ rational a, B+B* is scalar and a·c_K(a)=1
      ↔ ∃ rational r,z, U=r²+2z².

[KernelAdmission](formalization/KernelAdmission.lean) proves this for arbitrary
multipliers. It uses the complete actual kernel classification, not an assumed
parameterization. In this generic stratum all multipliers are exactly
`a=x(ue3+we7)+y(-we2+ue6)`, with field-unit equation `3U(2x²+y²)=1`.
The rational constructions are explicit:
`r=U(y+2x), z=U(y−x)` and `x=(r−z)/(3U), y=(r+2z)/(3U)`.

This criterion differs from reduction to the old `w=0` slice. Rational balanced
norm matching to that slice is possible exactly when `U` is a rational square,
even allowing a nonzero rational similarity ratio. Thus an admitted factor
need not admit that reduction. The actual original-lattice `U=17` application
has outer norm 68 and a represented pair of norm 306, with universal profile
equality. These values illustrate the two laws; they are not their proof.

[FullKernel](formalization/FullKernel.lean) and
[BoundaryKernel](formalization/BoundaryKernel.lean) classify all three coordinate
strata, including `s=0` and `t=0`, over characteristic-zero fields with `U≠0`.
The real nonzero balanced theorem supplies that last condition. Boundary
multipliers gain two directions, with exact field-unit equations

    U(z²+2k²+6x²+3y²)=1,
    ky+xz=0 (s=0), or 2kx+yz=0 (t=0).

Every scalar operator in this kernel has scalar zero and multiplier zero;
field units therefore exclude scalar operators. Zero coordinate labels and
rational denominators are retained, without dividing by `u` or `w`.

For the specified two-parameter multiplier family, [FullOperator](formalization/FullOperator.lean)
proves an all-ring imbalance identity and, on balance, `B=(1/2)L_v L_d`,
where `d=−s e0+t e4` and `v=−y e3+2x e6`. Its represented pairs are exactly

    i=λd+μUv,   j=μ bar(d)+λUv,
    normSq(i)=normSq(j)=2U(λ²+μ²),

with the required nonzero input condition. The literal ordered composition
preserves the complete field-norm polynomial for every real input.
[FullConjugateReturn](formalization/FullConjugateReturn.lean) connects these
coordinates to the actual original lattice. This family theorem applies on
the boundaries but does not exhaust their enlarged multiplier families.

The separately reviewed [discovery](discovery/DISCOVERY.md) supplies boundary
rank-one factorizations and represented planes at paper/external scope.
Their full Lean bridge and an invariant boundary lattice mesh remain the
[next task](NEXT_TARGET.md). The norm-20 rational field-unit nonadmission by
modulo-five descent also remains paper/external; Lean proves its distinct
norm-matching obstruction.

Complete profile converse, other components, complete original-weight source
coverage, uniform transfer, the signed every-height inequality and the exact
moving-height implication to RH remain open. Existing actual-height and
sign/ascent proofs are preserved. No statistics enter these proofs.

The [independent review](review/REVIEW.md) verifies a fresh pinned offline
Lean 4.28.0 build at default limits. All nine objects match the author build.
The complete audit covers 85 public, 60 private and 52 generated mathematical
constants, plus 31 named upstream suppliers: **228 distinct named audits**.
Only `propext`, `Classical.choice` and `Quot.sound` occur; there are no
admissions, unproved custom axioms, native shortcuts or raised limits.
Twenty preserved upstream source/object pairs and the exact local import
closure match prior validation. [Release validation](VALIDATION.json) preserves
all 7,271 prior research Lean paths and 53 separate Prime paths, accounting
for nine additions. Recheck with `python3 verify.py --check-only`.
