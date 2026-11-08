# V160 independent review

**PASS at the universal actual admission-properness scope.** Reviewer
`/root/v160_review` did not author or edit the mathematical sources. The paper
mechanism separately passes at the unformalized scope in `PAPER_REVIEW.md`.

The frozen mathematical source is `AdmissionProper.lean`, SHA-256
`de36ef352b3b34d51bba9393e2206e122efa65073b6ba79b11d40c4848a5816d`.
The explicitly authorized author-freeze SHA-256 is
`2f2d44783690bd30107a0911c3807f0de5f14fab02786cca555ef8d7cfdc2b1a`.

## Intended statements and substantive dependencies

`eq_zero_of_basis_scalarSymmetric` (line 1057) quantifies over every linear
operator on the original eight PB coordinates over an arbitrary
characteristic-zero field. If all eight actual coordinate-basis field
multipliers make it scalar-symmetric for the original weighted inner product,
the operator is zero. The scalar may depend on the multiplier but must work
for every pair of input vectors. No nondegeneracy, generic-coordinate, rank,
support, numerical, or count premise conceals the conclusion.

`basisDefect` and its vanishing lemma use literal `fieldMul`, `coordinateBasis`
and `weightedInner`. Sixty-four explicit recovery identities recover every
entry `F(e_j)_i`. All are used once in the zero-operator theorem; linearity and
the actual coordinate-basis expansion then extend zero to every vector. The
external rank certificate has no place in the dependency chain. These finite
identities are universally quantified coordinate algebra, not a sampled
operator theorem.

`inverseOuterGalois` is exactly the actual Galois map composed with the inverse
normalized outer `-A_b`. `admissionOperator_eq_fieldMul` identifies its field
multiplier with the literal V151 admission operator. The existing V151 inverse
law and the fully quantified Galois involution prove it nonzero when
`normSq b != 0`. Thus `exists_basis_not_admitted` covers all nonisotropic outers
over characteristic-zero fields. Over the reals, positive definiteness derives
that condition from `b != 0`; all eight labels and all coordinate-zero strata
are retained.

`normalizedBasisUnit_fieldUnit` proves the **full** original field-conjugate
unit equation for each real normalized basis direction. Nonzero scalar
invariance transfers the nonadmitted basis witness to a full real FieldUnit.
`real_exists_fieldUnit_not_admitted` (line 1306) makes that actual outer
conclusion explicit. It asserts a real unit, not a rational normalized unit.
Finally `admissionSubmodule` has the literal scalar-symmetry predicate as its
carrier; its ring closure and the two exact membership equivalences support
`admissionSubmodule_ne_top` and `real_admissionSubmodule_ne_top` (line 1388).
Properness is a proved submodule statement, not merely an informal label.

## Independent machine and provenance evidence

`run_build.py` rebuilt AdmissionProper, Inventory and Audit from an empty review
output directory using pinned Lean 4.28.0 Docker image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, network `none`, and default
proof limits. Exit code is zero, with no warnings/errors; source hashes stayed
fixed. Every object and the full log are byte-identical to the author build.

The actual environment inventory has **181 constants: 24 public, 133 private,
24 generated**. All are audited transitively, together with 12 named actual
suppliers: **193 distinct standard-only audits, 217 raw outputs**. Only
`propext`, `Classical.choice`, and `Quot.sound` occur. Source inspection and a
supplementary comment-aware scan find no admissions, custom axioms, native
shortcuts, or raised limits. The initial lexical scan's English word “admit”
was in the module comment; no proof source changed.

All **37 preserved source/object pairs** match the V151 validation, the recursive
non-Mathlib import closure is exact, and the first matching object in the actual
Docker LEAN_PATH mount order matches each recorded supplier. Baseline manifest
references match the saved 7,433-research/53-Prime source checkpoint; root's
release gate owns the full incremental preservation check. Evidence is in
`BUILD_RESULT.json`, `EVIDENCE_CHECK.json`, `IMPORT_CLOSURE_CHECK.json`,
`IMPORT_RESOLUTION_CHECK.json`, `OBJECT_COMPARISON.json`, and the frozen
`REVIEW_VALIDATION.json`.

## Boundaries

This theorem proves one algebraic supplier. Full four-circle/hyperplane
geometry, the V159 sphere/PB and stored-outer normalization wrapper, the
nonscalar normalized envelope/fiber assembly, projections in original integer
coordinates, actual shell counts, a cubic shell lower bound, residual decay,
baseline value/sign, and actual-height remainder remain separate. No dimension,
count, signed bound, uniform transfer, or exact RH implication is promoted.
The already proved actual-height connection is preserved. No live review jobs
or remaining review obligations; root owns release integration.
