# V156: complete identity admission on the remaining slice

For every characteristic-zero field, every outer

    b=(s,0,r,0,t,0,0,0), t≠0, q(b)=s²+3r²+t²≠0,

and every initially unrestricted eight-coordinate multiplier a, the actual
normalized identity-Galois operator is ScalarSymmetric exactly when

    a2=a3=a4=a5=0,   a7*r*s=0.

On this complete kernel the full original field-unit equation is exactly

    a0²+2a1²+3a6²+6a7²=1,   a0*a1+3*a6*a7=0.

Its unique symmetric scalar is 12*a6*r*s/q(b), without a FieldUnit premise.
When r*s=0, a7 remains available and the scalar is zero. When r*s≠0, a7=0.
No positivity, generic rank or nonzero determinant assumption is used.

The new necessity proof extracts seven exact coefficients of the actual
weighted symmetric operator. Polynomial elimination cancels only t*q² and q²;
it therefore covers every s=0, r=0, alpha=0 and determinant-zero intersection.
The converse and raw scalar identity have commutative-ring scope. The full
unit packaging reuses V155's proved four-coordinate field-product law; the new
result is its applicability to the complete arbitrary-multiplier slice kernel.

The [kernel proof](formalization/SliceKernel.lean) and
[actual admission proof](formalization/SliceAdmission.lean) also join this
slice with V155's complete b4=0 law. For every outer satisfying the preserved
V152 fixed-e6 detector and q(b)≠0, `KnownLocusKernel` is now the exact
identity-branch admission condition. The full field-unit law and the unique
scalar12*a6*b0*b2/q(b) hold across both pieces. The detector remains an explicit
premise; it has not been proved to include every exceptional outer.

## Evidence

The [exact discovery](discovery/REPORT.md) supplies reproducible polynomial
certificates from the original multiplication tables: 37 checks covering
1,094 polynomial entries, with a deterministic second replay. Its rational
examples and physical-isometry checks remain exact external regressions.
They are not premises of the Lean proof or substitutes for universal proofs.

The fresh author build uses pinned Lean4.28.0 and mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365, linux/arm64, offline, default limits.
`formalization/AUTHOR_VALIDATION.json` records the complete public/private/
generated inventory, named upstream transitive axiom checks and 48 preserved
source/object import pairs. Only propext, Classical.choice and Quot.sound are
permitted. There are no admissions, custom unproved axioms, native shortcuts,
raised proof limits or disabled linters.

Independent intended-object review and a fresh rebuild must pass before release;
their evidence belongs in [review/REVIEW.md](review/REVIEW.md) and
`review/REVIEW_VALIDATION.json`.
The frozen [release manifest](VALIDATION.json) is created only after that
review passes. The release also checks preservation of all7,416 prior research
Lean paths and the53 separately authorized Prime paths.

## Remaining dependency

The [next target](NEXT_TARGET.md) is rational ordered-factor realization on
this completed slice: determine exactly which admitted full units yield actual
rational collision factor pairs, with all boundary cases retained. Existing
paper conic exclusions and proved factor-plane laws are prior inputs.

Other outer/Galois components, factor sufficiency, original-lattice and
prescribed-shell intersections, complete source multiplicities and original
weights remain separate. Uniform actual H−G transfer, the independent signed
every-height bound and the exact growing-height RH implication are still open.
This classification neither proves those estimates nor discards either history
sign, factor order, parentheses, exact cut or actual height.
