# Independent V151 review

**PASS at the stated Lean scope.** Reviewer: `/root/v151_review`, a fresh
nonauthor assigned only this review. No mathematical source was edited.

The reviewed candidate hash is
`8a0fe300a32e30adb26f26afa0d786c2d8acc5208f7bf076bb3b73150b29661a`;
the author freeze is
`9ab1d37d0263fab4e86643a5091342dee2457e6f11c052e655f7bffba8593edd`.
All candidate files, REPORT, NEXT_TARGET and root verify.py are frozen in
[REVIEW_VALIDATION.json](REVIEW_VALIDATION.json). The read-only check is
`python3 review/verify_review.py` from the V151 directory.

## Intended objects, hypotheses and quantifiers

`CollisionCore` uses the original eight PB coordinates and literal octavian
product `star`, with physical form diag(1,2,3,6,1,2,3,6). Its outer is exactly
`V134.outer b v = star b (star h (star (octConj b) v))`, where h is coordinate4.
The separate field multiplication remains the original commutative coordinate
product. Preserved supplier sources/objects and original-table provenance match.

The operator is `T = normalizedPairLinear i j ∘ normalizedOuterLinear b`, where
`A_b = q(b)⁻¹ outer(b)` and `normalizedPairLinear i j = q(i)⁻¹ L_j L_i`.
The definition correctly uses `pairOperator j (octConj i)`: that supplier
conjugates its second argument, so replacing it by `pairOperator j i` would
change the intended operator. No such replacement occurs. Norm multiplicativity
and the positive physical form prove isometry; the exact rational cast bridges
prove rationality. Both are derived, not additional premises of the final
collision endpoint. The normalized outer has square −I, with explicit nonzero
norm for the inverse laws. Both inverse directions are proved.

The endpoint `actual_collision_representation` is universal over **all eight
rational coordinates** of b,i,j with b≠0 and q(i)=q(j)>0. The substantive profile
hypothesis is explicitly `∀ y : VecR, fieldNormPoly (T y) = fieldNormPoly y`.
It is not a sample, a rational-only hypothesis, or a conclusion for every
positive equal-norm pair. V150's preserved theorem applies to the constructed
linear map using its newly proved rationality/isometry. It yields one rational
a and fixed Boolean e,d,k **before** every real input, with the full equation
`fieldMul a (fieldConj a) = ![1,0,0,0,0,0,0,0]`. There is no balanced support
restriction, no four-coordinate multiplier restriction, and no identification
of the independent imaginary label k with the linked e*d sign.

`admission_eq_pair` removes the actual normalized outer with its inverse −A_b.
It proves

    B(y) = −q(b)⁻¹ fieldMul(a, galoisMap(e,d,k,outer(b,y)))
         = q(i)⁻¹ star(j,star(i,y)).

`actual_collision_admission` retains the same witnesses and proves the real
weighted symmetric scalar exactly `2 weightedInner(j,octConj i)/q(i)`.
`actual_collision_rational_admission` takes those witnesses without replacing
them and retains both all-real identities while deriving rational admission
and its exact rational scalar by injectivity of castQ. The real scalar also
follows for these witnesses from the retained real pair identity and
`scaled_pair_symmetric_part`. The e=false identity with
`V146.negativeOperator d k b a` is exact, including its sign and normalization.
`ScalarSymmetric` means precisely the existence of this scalar for every pair
of test vectors; it is not an octavian-factor existence predicate.

## Machine evidence and preservation

The fresh build ran from 2026-10-31T14:33:42Z to 14:34:41Z, exit0, with no Lean
warnings or errors. It used the pinned offline linux/arm64 image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`,
Lean4.28.0 commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, at default limits. Source and
supplier hashes were identical before and after the build. The earlier
sandbox attempt stopped at Docker socket access before compilation; its log
is preserved in `attempt-sandbox/`. The authorized rebuild used the same
read-only source mounts and no network.

All **five** objects match the author byte for byte. Exhaustive module-attributed
kernel enumeration covers **36 public, zero private and 26 generated constants**,
including three generated supplier equations outside the V151 namespace.
Together with 22 distinct named suppliers this gives **84 distinct axiom audits**
(120 raw outputs). Only `propext`, `Classical.choice` and `Quot.sound` occur.
Inventory/Audit implementation auxiliaries and the extra worker AuditCore
module are instrumentation. No mathematical source contains admissions,
custom axioms, native shortcuts, altered limits or linter-disabling options.
The independent gate reconstructs source declarations and generated names,
compares both complete inventory and named outputs, and checks all expected
imports resolve to the exact preserved objects under the wrapper's search order.

The exact non-library closure contains the three new mathematical modules and
**34** preserved source/object pairs, all source-matched in V150's release.
All **7,385 prior research Lean paths and 53 Prime paths remain unchanged**.
The six additions are the three mathematical sources, Inventory, Audit and
the worker's instrumentation-only AuditCore. There are no unaccounted Lean
paths. [check_evidence.py](check_evidence.py) recomputes these checks;
[SOURCE_PRESERVATION.json](SOURCE_PRESERVATION.json) and
[OBJECT_PROVENANCE.json](OBJECT_PROVENANCE.json) retain their evidence.

## Bounded conclusion

This completes the actual-data specialization of V150 and the necessary
scalar-adjoint admission interface. It does **not** prove complete admission
classification for arbitrary outer components, or that FieldUnit plus
ScalarSymmetric suffices for actual equal-norm octavian factors. Original
lattice/prescribed-shell intersections, complete multiplicities and arithmetic
weights remain separate. Uniform transfer, independent signed control and the
exact growing-height implication to RH remain open. The reviewed REPORT and
NEXT_TARGET preserve those exclusions and require a substantive new component
law rather than repeated rank systems or finite scans.

No live jobs or further review work remain. Root owns release/map integration
and the external task packet; the coordinator owns its canonical checkpoint.
No successor task was launched.
