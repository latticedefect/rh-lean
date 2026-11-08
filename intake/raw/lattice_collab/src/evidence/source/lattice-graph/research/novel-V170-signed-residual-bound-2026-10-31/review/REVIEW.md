# Independent V170 review

**PASS at the exact full-denominator finite signed residual bound scope.**
Reviewer `/root/v170_review` did not author or edit any mathematical source.
Reviewed author freeze SHA256:
`b13527283049add9d81d616b6c474cd9c714a3112f19f325b9630f0372630521`.
All obligations of this bounded review are complete; no successor or live job remains.

## Intended objects and quantifiers

`FiniteAggregate.lean` sums over every actual `ShellIndex m`, with the original
weight `1 / V158.shellCard m`. The summand is the unchanged complete ordered
`V158.outerCount` for a nonpreserving outer and zero otherwise. Its predicate
still tests preservation of the whole actual sphere profile. Each V169
constant is chosen before every positive return shell; finite choice and the
nonnegative weighted sum give one `C_m ≥ 0` before every `n ≥ 1`. There is no
remaining mathematical supplier premise and no claim of one constant over
arbitrarily varying outer shells.

`ActualResidual.lean` retains the complete shell-three contribution minus the
complete shell-two contribution. Its definitional equality identifies the
literal V159 residual with this numerator divided by
`D_n = V158.shellCard n * collisionNormalization n`. Nonnegativity and the two
separate upper estimates yield `-C₂ n² ≤ numerator ≤ C₃ n²`. Existing actual
shell positivity and normalization positivity give `D_n > 0`; division retains
both denominator factors. The proof uses `K = max C₂ C₃` before all `n ≥ 1` to
obtain `|e_n| ≤ K n² / D_n`. The final theorem applies the unchanged V159
baseline identity to prove the identical bound for the complete
`signedHistoryCoefficient - c_id`.

I inspected every authored proof and the substantive V169/V159/V158 suppliers,
including the full `Bool × S₂ × S₃` source, actual ordered pair predicates,
normalization and literal map order. Every shell element and multiplicity,
physical `1/12` scale, and all positive integer shells including prime powers
remain. I explicitly queried all nine public elaborated types, 13 additional
supplier/object types and 25 definitions against fresh objects. Details are in
`SOURCE_SEMANTIC_CHECKS.json`, `SEMANTIC_REVIEW.json` and
`elaborated-quantifiers.log`.

## Independent build and provenance

A new empty `build-fresh._2c3ii4p` directory received the four-module build
using the pinned offline image, default proof limits, Lean 4.28.0 and mathlib
revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Build and type-query exits are
zero, without errors or warnings. All four objects and the complete build log
are byte-identical to the frozen author build; source hashes before and after
match. `BUILD_RESULT.json`, `TOOLCHAIN_CHECK.json`, `OBJECT_COMPARISON.json` and
`EVIDENCE_CHECK.json` record exact commands, versions, logs and hashes.

The fresh environment inventory contains 18 mathematical constants: nine
public, zero source-private and nine generated. All are transitively audited,
including the generated V159 `e_n.congr_simp` located in the new module. There
are 27 distinct named audits, 36 raw audit entries and nine named upstream
suppliers. Every axiom is among `propext`, `Classical.choice`, `Quot.sound`.
The supplementary source scan found no admissions, custom axioms, native
shortcuts or raised limits.

The exact recursive closure contains 95 preserved source/object pairs, all
hash-matched to prior release validations. Runtime `Lean.findOLean` resolves
all 95 plus the two fresh mathematical modules to the exact expected objects;
mount precedence agrees. All 7,488 prior research and 53 Prime sources remain
unchanged. Four authorized additions give 7,545 total Lean paths. Canonical
recovery independently passed 56 manifests / 4,739 unchanged files. The known
plugin cap metadata issue does not change this evidence.

## Scope and handoff

`REPORT.md`, `NEXT_TARGET.md`, the bounded denominator audit, its 18 source
hashes, and `verify.py` agree with this scope. The gate's required review schema
is supplied; root owns release recording. V169 review runners were adapted as
software only, with fresh V170 evidence and counts.

The actual normalized residual law is proved. No denominator lower growth,
residual decay, original-weight summability, baseline value/sign, reader
calibration, height remainder, uniform transfer, signed every-height control,
or exact moving-height RH implication is proved. Existing actual-height results
are preserved. The sufficient cubic actual-shell lower target remains **open**:
one `c > 0` before all `n ≥ 1`. Historical `240σ₃(n)` prose/finite computations,
concrete Gram identities and the real-variable `depth_octonion` identity do
not discharge it. The saved V127 frame-image/counting bridge is a next inspection
target, not a proved count law. Root and coordinator may integrate only the
scoped V170 result.
