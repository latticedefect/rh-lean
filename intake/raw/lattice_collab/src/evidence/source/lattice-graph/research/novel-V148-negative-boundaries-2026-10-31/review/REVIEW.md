# Independent V148 review

**PASS at the stated Lean scope.** Reviewer: `/root/v148_review`; no V148
mathematical authorship and no source edits. Both successful fresh builds match
the corrected frozen sources; all seven reviewer objects are byte-identical
to the author objects.

The intended-object semantic review covers the exact frozen `REPORT.md` and
`NEXT_TARGET.md`, recorded in `ROOT_REPORT_SCOPE.json`. The principal endpoint
is `DesertOctavian.V148.negative_balanced_rational_factors_nonzero`: for every
rational nonzero balanced `quaternion s u t w`, every full field-unit multiplier
`a`, both delta/kappa labels, and the stated scalar-symmetric actual operator,
there are rational nonzero ordered factors with equal positive physical norm.
The universal input vector is retained. No desired factorization is hidden in
an input premise. `ScalarSymmetric` defines the admitted operator family and
allows a nonzero scalar symmetric part.

`negative_rank_actual_labels` extracts W/B4 labels from V146's complete
actual-unit equivalences. V139's `matrix_rank_one_iff` handles all four pivots,
zero matrix, zero rows and zero columns over the same field; no preferred
nonzero coordinate or extension field is assumed. `rankAlpha_operator` checks
all four signed polynomial products over commutative rings. `rankAlpha_field_product`
uses the complete field product, and `negative_rank_operator` restores the
original physical normalization N=2Q. With c nonzero, the exact product norm
is c²; the real Gram is positive. `negative_rank_actual_pairs` and
`negative_rank_explicit_pair_iff` therefore exhaust the real input plane and
force the ordered output. `rank_pair_norm_formula` and `rankIn_positive`
supply equal norms and positivity for every nonzero parameter pair.

`B5_rational_one_axis` uses all three full-unit cross equations and the proved
nonsquareness of 2 over the rationals. Its conclusion is rational-only. The
four signed axis constructors preserve the conic weights 1,2,3,6 and the
coordinate planes (1,5), (3,6), (2,4), (0,7). `axis_actual_pair_iff` explicitly
requires a nonzero axis and nonzero input; `axis_actual_pair_norm` additionally
requires the unit conic. Positive Gram is established rather than presumed.
For a zero axis, `axis_scalar_actual_pair_iff` and `axis_scalar_full8` give
±identity with a unique equal-norm output for every nonzero eight-coordinate
input. No scalar endpoint, zero label or signed conic overlap is discarded.

`negative_balanced_rational_factors` splits kappa, then every s/t boundary.
Positive kappa is confined by the proved V146 rational admission theorem;
negative kappa uses the appropriate W/B4 or rational B5 law on boundaries and
the preserved V147 same-field theorem in the interior. Balance and nonzero
outer supply every required positive denominator. The final theorem separately
proves output nonzero. Boundary factor norms need not equal Q.

`OBJECT_PROVENANCE.json` records the actual operator, full unit and distinct
conjugations. The current `star`, `fieldMul` and weighted physical `normSq`
bodies match the original preserved tables exactly; the existing integer/cast
bridges remain imported. `FieldUnit` is an eight-coordinate vector equation,
not scalar physical norm one. The exact original multiplication, factor order,
parentheses and N=2Q normalization survive throughout. V144's exhaustive pair
supplier receives its proved nonzero scale and positive Gram hypotheses.
Unchanged V147 paper/external evidence is preserved without replay and is not
a premise replacing any V148 Lean proof.

The first independent build reproduced two `No goals to be solved` errors in
cosmetic `rankP_norm`/`rankR_norm` tactic sequencing. Its logs and source hashes
are preserved under `attempt-1/`. `CANDIDATE_REPAIR.json` records the inspected
two-line tactic repair, unchanged statements and refreshed candidate hashes.
The successful corrected independent build is the sole reviewer build used
for this verdict; the failed attempt supplies no mathematical validation.

The fresh offline pinned build uses Lean 4.28.0 and mathlib commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` with default proof limits. It exited
zero without warnings or errors. The exhaustive inventory contains 56 public,
117 private and 41 generated declarations; together with 22 named suppliers
this gives 236 distinct transitive audits (409 raw outputs). Only `propext`,
`Classical.choice` and `Quot.sound` occur. No admissions, custom axioms, native
shortcuts or raised limits occur in the checked source closure.

All 62 preserved source/object supplier pairs match their validated releases.
The actual candidate closure imports 36 of them; 26 are explicitly preserved
but unused. All 7,360 prior research Lean paths and 53 separate Prime paths are
unchanged. Eight new Lean sources are accounted for: five mathematics modules,
Inventory/Audit, and the instrumentation-only `analysis/rank/RankAudit.lean`.
The original corpus and previous validated research snapshots are unchanged.

Build, exhaustive audit, source/object comparison and preservation results
are recorded in `REVIEW_VALIDATION.json`. `verify_review.py` is read-only;
it never repairs or regenerates evidence. This review freezes the exact root
report, next target, author freeze, sources, suppliers and review artifacts.
Canonical navigation and runtime packets are excluded from reviewed prose.

No arbitrary-real B5 exhaustion, original physical-lattice or prescribed-shell
return, full-profile converse, complete source multiplicities, original-weight
coverage, signed every-height bound, uniform H−G transfer or exact moving-height
RH implication is claimed. `NEXT_TARGET.md` is a conditional prospective profile
criterion and rational descent task; this review starts no successor.

All reviewer jobs are complete. No unresolved review issue or live job remains.
Root owns release integration and the coordinator owns canonical promotion.
