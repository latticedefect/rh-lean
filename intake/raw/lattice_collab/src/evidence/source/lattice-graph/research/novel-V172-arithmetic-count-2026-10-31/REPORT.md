# V172 Hurwitz arithmetic realization

This release supplies exact arithmetic ingredients for the open odd-level
four-square lower count. The objects are the actual rational Hamilton
quaternions whose coordinates are either all integers or all half-integers.
Their norm is the sum of four coordinate squares. This auxiliary algebra
does not identify its multiplication with the original octavian product.

## Statements

- `HurwitzOrder.lean`: the integer-basis carrier equals the two cosets, is
  closed under the actual operations, and has nonnegative integer norm.
  Every element has a **right** norm-one Hurwitz unit associate with integer
  coordinates, with explicit inverse and unchanged norm; no oddness or
  nonzero assumption is needed.
- `HurwitzDivision.lean`: every rational quaternion has a Hurwitz point at
  squared distance at most 1/2. For a,b in H with b≠0 there are q,r in H
  satisfying a=b*q+r and N(r)≤N(b)/2<N(b).
- `HurwitzPrincipal.lean`: every nonzero concrete right ideal of H has a
  least-norm generator b. It can be chosen with integer coordinates without
  changing the ideal or its minimum. The full equivalence is
  x∈I iff x=b*q for some q∈H. An explicit theorem identifies the integer
  quaternion norm with the ordered four-square form.
- `NormLift.lean`: if N(a)=m*c and tr(a)=1+m*k for integer m,c,k, then
  a′=a+m(1−c) stays in H and has the same residue modulo m, with exact norm
  N(a′)=m+m²[k(1−c)+(1−c)²]. Positive divisibility in both directions then
  forces a generator norm to equal m. This identity imposes no prime or
  squarefree restriction; existence of the initial labelled lift is separate.

## Evidence and limits

The release gates are the fresh combined default-limit pinned Lean4.28 build,
all authored/environment/supplier transitive axiom audits, preserved prior
source hashes, and nonauthor review in `review/REVIEW.md`. Only propext,
Classical.choice and Quot.sound are permitted. `VALIDATION.json` records the
completed gate; before it exists, the package remains a Lean candidate.

`analysis/quaternion/ARGUMENT.md` is the larger paper construction, supported
by 211 exact finite label diagnostics, not a universal Lean count proof.
The alternative five-free-coordinate experiment remains conditional on an
unsupplied universal three-square representation theorem. Neither experiment
is a mathematical premise in these Lean sources. No global novelty claim is
made for the auxiliary Hurwitz arithmetic.

Modular splitting for every odd prime power/composite, the concrete labelled
right ideals and determinant identity, exact norm-m realization for each
label, injection/cardinality, odd-split concatenation and cubic actual-shell
growth remain open. V171 supplies the verified R8(2n)≤actual shell-cardinality
bridge; this release does not yet supply its lower-growth input. V170 signed
residual, actual height, original weights and the separate uniform transfer,
signed control and exact RH implication remain intact and open where before.
