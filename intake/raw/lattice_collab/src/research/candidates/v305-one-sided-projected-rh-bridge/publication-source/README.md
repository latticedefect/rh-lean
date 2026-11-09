# V305 publication adapter — source review required

This directory contains unexecuted metadata-adapter source and its exact input
plan. It does not contain acceptance, a release, or a registry promotion. No
adapter/parser execution, syntax checks, tests, Lean builds, network or Git
actions were performed by this source-preparation task. Root must obtain
independent engineering review of these exact bytes before the metadata run,
then independent review of the generated projections before accepting them.

The adapter is a bounded adaptation of V303 `publication/prepare_publication.py`
at `e404178c82f3ffb89d8ecf06473f43008fa37c3673eab8383e8f0cb810e78bb8`.
V298 release-r2 supplies the existing theorem-unit status convention. The
source has one required argument, the independently reviewed projection-plan
SHA-256; that plan also freezes this script, this README and every retained
input. No executable reproduction recipe is added here. Portable documentation
remains the separate draft that root will review and publish later.

The only imported executable input is the unchanged, pinned `audit_schema.py`;
the adapter calls only `audit_text` and `normalize` on retained metadata. It
never invokes the author/reviewer runners, compiler or repository verifier.
The two subprocess calls are the existing exact-session driver and exact-path
write checks, repeated before the output-directory creation and each new file.
All output files use exclusive creation. Inputs finish checking before writes.

`PROJECTION_PLAN.json` enumerates files explicitly from the immutable 143-file
author freeze and 114-file reviewer freeze. Absolute freeze keys must have
canonical spelling and both lexical/resolved repository containment; aliases,
symlinks and normalization collisions are refused. The adapter keeps the raw
audits, unchanged compatibility bytes, normalization, source/build plans and
snapshots, source reviews, final review, receipt and sanitized supervisor.
Actual objects and local admission/runtime records retain historical hashes
only. No directory is copied or enumerated recursively. One pinned historical
native preparation JSON is read solely to reconcile dependency revisions and
cache trust; its inventories, object files and native directory are not read or
exported. Historical source staging/cleanup/composition references come from
the embedded author-plan provenance and are not treated as final suppliers.

The final V305 review schema is inspected literally: reviewer identity is the
string `/root/v305_independent_acceptance`, with nonauthorship stated in the
pinned final review. There is no invented `authored_candidate` JSON field.
The 42 author targets and their fresh reviewer source/object/log identities
remain distinct from `ExpectedSurface` and `ExpectedAudit`. Candidate records
are 108 owned, 108 exactly-once axioms, 1,133 direct constants and 234 modules;
the independent harness has 51 owned/51 axioms and 190 direct constants, with
245 modules in the combined defining-module inventory. Historical object hashes
are compared as metadata; the adapter does not revalidate kernel objects.

The failed metadata preflight (tool session 62317, zero compiler calls) remains
linked through the original correction, initial files and corrected engineering
review. The successful independent build is session 40619 with zero compiler
retries. Private wrapper bytes remain local; their recorded hashes stay in the
unchanged correction/supervisor records. No mathematical source correction
occurred.

The adapter generates only these new files under the sibling `publication/`:

| Output | Field sources and boundary |
| --- | --- |
| `FREEZE.json` | Exact enumerated input identities; original author/reviewer freezes and plan provenance; no generated-output references. |
| `AUTHOR_BUILD.json` | Original `AUTHOR_AUDIT.builds`, counts, owned/axiom/direct inventories and compiler metadata; lock/native dependency revisions; only `V305Audit` aliases `Audit`, with the unchanged compatibility log and authoritative raw-log linkage. |
| `REVIEW_VALIDATION.json` | Final `VALIDATION`, `INDEPENDENT_BUILD`, `REVIEW`, `RECEIPT`, reviewer freeze and source-review links; separate candidate/harness records and original supervisor history. PASS inherits the pinned final review, not this adapter's authorship. |
| `ROOT_ACCEPTANCE_PROPOSAL.json` | Draft evidence identities, counts and open hypotheses; accepts nothing. |
| `RELEASE_PROPOSAL.json` | Draft V303/V298-shaped release with the union of retained inputs and generated evidence projections; excludes itself and the later receipt. |
| `PROJECTION_RECEIPT.json` | Input/output hashes and counts; excludes its own hash and asserts no acceptance or registration. |

Every scope comes from the frozen author plan and must agree with the final
validation. The endpoint is
`DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound`:
for one explicit fixed real sigma=1 or sigma=-1, the literal
`OneSidedProjectedTwoWidthBound sigma` implies actual Mathlib RH. The premise
retains every positive epsilon, all sufficiently large real starts, each width
2/4, all prime powers, n=1 compensation and the compact initial interval.
The full author plan, exact endpoint source and independent surface harness are
retained evidence, not a claim of worldwide novelty.

The proposed release status `lean_verified` follows the existing verifier's
conditional-theorem-unit convention. The mathematical and canonical claim
classification is explicitly `lean_conditional`. Both `remaining_inputs` and
`open_assumptions` retain `OneSidedProjectedTwoWidthBound sigma`. The arithmetic
premise, H/S/I and unconditional RH remain open. Actual-height and V200 transfer
results and the accepted V298/V265 bridges retain their scopes.

No `ROOT_ACCEPTANCE.json` or `RELEASE.json` is created. The proposals remain
`DRAFT_NOT_ACCEPTED`, cannot pass registry admission, and require the root's
separate decision after independent projection review. The repository verifier
is untouched. Evidence direction is retained inputs → freeze → projections →
draft decisions; the receipt hashes preceding outputs only, avoiding cycles.
