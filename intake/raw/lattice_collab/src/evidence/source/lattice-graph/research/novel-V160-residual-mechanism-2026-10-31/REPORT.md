# V160: universal admission obstruction

**Independently Lean verified.** Clean default-limit build, standard-only
transitive axioms and fresh independent rebuild all pass.

The actual ordinary field multiplication imposes a universal obstruction:
if every basis multiplier makes a linear operator scalar-symmetric in the
physical weighted inner product, the operator is zero. The verified Lean
scope is arbitrary characteristic-zero fields, with the actual inverse-outer
specialization for every nonzero real outer and every one of the eight Galois
labels. It imposes no generic-coordinate or previously classified-stratum
hypothesis. The full real FieldUnit locus is also not contained in admission: a
normalized actual basis direction supplies a witness outside it.

The actual endpoints are `eq_zero_of_basis_scalarSymmetric`,
`real_admissionSubmodule_ne_top`, and `real_exists_fieldUnit_not_admitted` in
[AdmissionProper.lean](formalization/AdmissionProper.lean).

The proof uses exact coordinate recovery identities checked by Lean against
`fieldMul`, `coordinateBasis` and `weightedInner`. The external 512×64 rank
certificate guided those identities; it is not an assumed rank computation
inside the proof. No statistics or finite shell tests establish the law.

Why this matters: a varying family of factor planes cannot be bounded merely
by bounding one plane. This obstruction restricts the varying multipliers
uniformly. [The paper argument](discovery/DISCOVERY.md) then proposes a
three-parameter unit locus and one-parameter represented fibers, followed by
a finite coordinate projection argument for all dilations. It gives a
candidate C_n(b) ≤ K_b n² for each nonpreserving actual outer.

The full unit geometry, actual sphere/PB and normalization bridge, fiber/dimension
assembly, finite projections in original integer coordinates and actual-shell
count are **not Lean proved by this release**. Neither are a cubic shell lower
bound, residual decay, numerical baseline, actual-height remainder or any of
the three remaining RH duties. The new algebraic law is one precise supplier.

The combined default-limit build checks 181 module constants: 24 public,
133 private and 24 generated. All 193 distinct transitive axiom audits use only
`propext`, `Classical.choice` and `Quot.sound`. All 37 imported source/object
pairs retain their previously validated hashes. All three fresh objects and the
complete build log match the independent rebuild byte for byte. All 7,433 prior
research +53 Prime Lean paths are unchanged; three additions give 7,489 total.

[Validation](VALIDATION.json) · [Independent review](review/REVIEW.md).

[Next bounded proof and quantitative dependencies](NEXT_TARGET.md).
