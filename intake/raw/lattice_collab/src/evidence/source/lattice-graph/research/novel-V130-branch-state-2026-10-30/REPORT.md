# V130: quadratic state for every multiplicative branch

**Lean proved; independent semantic review and fresh build PASS.** This is an
actual-object algebraic continuation law. Complete original-return calibration
and all three RH obligations remain open.

For the original eight real radical coordinates, retain one matrix per branch:

\[
P(x)_{ij}=x_i x_j.
\]

The four modulus measurements used in V129 are linear readouts of P. Keeping
the cross-coordinate entries supplies the information those measurements lose.
The state retains magnitude and identifies exactly x with −x, including zero.
External history signs, labels, weights and multiplicities remain separate
indices; they are not identified with this coordinate antipode.

## Exact update and observable

Let \(e_a\) be the coordinate basis and
\(c^i_{ab}=(e_a\star e_b)_i\), evaluated using the imported actual octavian
product. Define

\[
B(A,D)_{ij}=\sum_{a,b,c,d}c^i_{ab}c^j_{cd}A_{ac}D_{bd}.
\]

[QuadraticBranch.lean](formalization/QuadraticBranch.lean) proves
`quadraticState_star`: for every real x,y,
\(P(x\star y)=B(P(x),P(y))\). The structure constants come from the actual
product, with a proved basis expansion. This is the usual quadratic lift
specialized and connected to this project's algebra, not a claim of a new
general tensor construction.

`state_modulus` recovers N, cm2, cm3 and cm6 linearly. `stateInteger_eq`
recovers \(J=9\,\mathrm{fieldNormPoly}(x)\) by an explicit degree-four
polynomial in P. Its value is an integer on the actual physical octavian
lattice, using the verified V123 supplier. For positive N(x),
`quadraticState_leftRotate` proves the normalized update
\(P(\mathrm{leftRotate}(x,y))=B(P(x),P(y))/N(x)\).
Normalized outputs generally have real J values; lattice integrality does
not automatically extend to them.

`statePhase_eq` preserves the existing `coordinatePhase` for every real
height t, with its unchanged total-log convention at zero. The tree and
indexed-weight phase corollaries retain that same height explicitly.

## Every branch retained

[BranchTrees.lean](formalization/BranchTrees.lean) proves compatibility for
every finite bracketed multiplication tree and every leaf assignment. Each
tree retains its factor order and parentheses. The indexed readout theorem
works pointwise before any optional finite weighted sum, for arbitrary complex
weights and an arbitrary common function of J. Coincident outputs can remain distinct
indices, so multiplicities and external signs need not be discarded.

The caller supplies this indexed family. The theorem does not construct or
certify a complete enumeration of the original arithmetic source. It does
not replace the family with a mean matrix or claim equality of different
parenthesizations.

V129's actual equal-modulus inputs U and V have P(U)00=1 and P(V)00=0.
`continuation_states_distinct` separates them; `continuation_lifted_outputs`
retains their verified next values 112896 and 1329408 under the same left
factor. These are scaled field norms, not yet the original gate index n.

## Exact information boundary

`quadraticState_eq_iff` proves P(x)=P(y) iff y=x or y=−x.
`no_quadratic_add_reader` proves that no function of the two separate quadratic
states can compute P(x+y) for every x,y. Addition needs relative-sign/cross
information. The theorem covers the multiplicative syntax here, not the full
additive Prime language.

An interior edit requires the tree and relevant leaf/subtree states to be
retained and reevaluated. The endpoint matrix alone does not recover a
factorization or its history. No claim of full history, minimal memory,
64-bit storage, or a 144-state bound follows.

## Evidence and next obligation

The [bounded screen](screen/SCREEN.md) records the source search and exact
scope. V112 already has a broader finite-unit-action paper result; the
existing Roots24 closure/Moufang proofs were reused as context, not repeated.
This bundle uses universal algebraic Lean proofs, not numerical statistics.

The [independent review](review/REVIEW.md) checks 44 authored declarations,
7 generated tree declarations and 26 substantive upstream suppliers: 77 named
transitive axiom audits, using only `propext`, `Classical.choice` and `Quot.sound`.
Both pinned Lean 4.28 builds are clean at default limits; the three compiled
objects are identical. Ten imported source/object pairs match preserved
release manifests. The [release validation](VALIDATION.json) records the
incremental source check: all 7,240 prior research Lean files remain unchanged,
with three new mathematical source/audit files. No numerical scan was needed.

Next identify the complete indexed pushforward with the original shell-return
reader at each arithmetic index, retaining multiplicities, normalization,
prime powers, original weights/taper, exact cuts and real height. The V121
root-family frequency expansion is already proved; its identification with
these shell coefficients is separate. After calibration, an independent signed
inequality is still needed. Uniform H−G transfer and the exact moving-height
G-bound-to-RH implication also remain open.
The [exact successor](NEXT_PROOF.md) specifies the complete shell interface
and separates that mechanical identification from new signed-coefficient
discovery.
