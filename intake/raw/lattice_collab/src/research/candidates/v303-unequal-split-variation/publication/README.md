# V303 publication metadata preparation

`prepare_publication.py` is source-only and has not been executed. It adapts the
V298 publication record shape for the unchanged `tools/verify_current_proofs.py`
and `tools/source_inventory.py`. It neither invokes Lean nor opens objects or
cache inventories, performs recovery, accepts a claim, edits canonical state,
or uses Git or the network. Only the frozen native PREPARATION.json metadata is
read to reconcile dependency revisions with the committed lock.

Do not run until the complete author build and final independent reproduction
and intended-object review have passed, root has reviewed this adapter, and
root has independently checked every supplied hash. The earlier source-only
review is not the final acceptance verdict. Final review conventions are
`review/evidence/VALIDATION.json`, `INDEPENDENT_BUILD.json`, `RECEIPT.json`,
`review/REBUILD_PLAN.json`, and `review/REVIEW.md`. Both runs must cover exactly
34 modules: 25 upstream, eight owned, and UnequalSplitAudit.

From the repository root, the later metadata-only invocation is:

```sh
python3 -I -B research/candidates/v303-unequal-split-variation/publication/prepare_publication.py \
  --author-freeze /ABSOLUTE/CANDIDATE/FINAL_AUTHOR_FREEZE.json \
  --author-freeze-sha256 FINAL_AUTHOR_FREEZE_SHA256 \
  --author-audit-sha256 FINAL_AUTHOR_AUDIT_SHA256 \
  --raw-audit-sha256 FINAL_UNEQUAL_SPLIT_AUDIT_LOG_SHA256 \
  --compat-log-sha256 FINAL_LEAN_FULL_CHECK_LOG_SHA256 \
  --independent-build-sha256 FINAL_INDEPENDENT_BUILD_SHA256 \
  --validation-sha256 FINAL_VALIDATION_SHA256 \
  --review-sha256 FINAL_REVIEW_SHA256
```

The author freeze filename is explicit because it is finalized after the build.
It must live directly in the candidate directory and use the V298 `counts`,
`scope`, and `files` schema: `files` maps candidate-relative paths to hashes.
Required members are every SOURCE_PREPARATION.json member, that manifest itself,
final author audit, normalization and compatibility log, all 34 raw build logs,
run/BUILD_RECORDS.json, run/BUILD_CONTEXT.json, and the retained launch
AUTHOR_BUILD_PLAN.json and SOURCE_PREPARATION.json. Rebuildable object members
are recorded as historical omissions without opening or shipping them.
Private wrapper/runtime exports must be excluded.

The adapter pins the final source preparation d1dbc4cd, author plan e5265b27,
parser 1506833c and provenance 11727266 (full digests are in the script). It
retains and pins the final sources. SOURCE_PROVENANCE.json preserves the exact
historical development hashes and diffs, including six approved unused-binder
renames; shared definitions are unchanged. Superseded development sources,
successful source snapshots and diagnostic logs are listed as historical
omissions, not final build suppliers. The adapter does not read, ship or require
those development files to be present; all existing local files remain untouched.
Immutable final raw evidence
and original absolute native paths remain historical provenance, never portable
execution instructions. The projections use repository-relative file identities
and a historical-command-record link; they do not export absolute cache/runtime
commands. Root must still run the existing source-publication secret scanner on
the focused staged tree.

Outputs are new `FREEZE.json`, `AUTHOR_BUILD.json`, `REVIEW_VALIDATION.json`,
`ROOT_ACCEPTANCE_PROPOSAL.json`, `RELEASE_PROPOSAL.json`, and
`PROJECTION_RECEIPT.json`, all in this directory. Every write checks the exact
lead session and path immediately beforehand; existing outputs are never
overwritten. The portable freeze contains only retained inputs and excludes
generated adapters/proposals, so the dependency chain has no hash cycle.
SOURCE_REVIEW.json already lives in the repository and is retained unchanged.

The compiled owned inventory, axioms and direct constants must agree exactly
between author and reviewer. Counts are derived from those records, not copied
from another unit. UnequalSplitAudit is aliased to the verifier's `Audit` target;
its log points to the already-derived lean-full-check.log. The adapter checks
that projection against the pinned parser and raw audit, preserving exactly one
axiom record per owned constant. The full raw audit remains authoritative.

Authors are recorded by contribution: Codex/root and its Variation worker own
shared definitions, ActualKernel, Variation and Reassembly; Claude's scratch
worker owns Dictionary and Dilations; Antigravity App workers own Prefix and
Euclidean. The final nonauthor reviewer is /root/v303_acceptance_review.
Publication metadata construction is not a new independent mathematical review.

The complete unit is `universal_unequal_split_representation_bound` and
`actual_unequal_split_representation_variation_bound`, with the stronger internal
`mobiusLift_repBounded_twentyfour`. Retain every positive splitRow column and
all-natural-index RepBounded equality. The universal endpoint has L >= 4,
Even L, supported k, k(1)=0, zero total, and cost
12 * (2 + 4/log 2) * L * totalVariation L k. The internal bound is 24 L TV.
The actual endpoint uses literal ktildeZeroExt, natural starts x >= 256 and
widths 2 or 4, with cost
12 * (2 + 4/log 2) * w * (3 J0 + 2 M0) * sqrt(x).
Both boundary jumps are retained. This structural square-root cost theorem has
no unresolved supplier in its stated scope; H, signed subpower control,
original S, moving-height I, V265 and unconditional RH remain open. V200,
actual height and the accepted V298 H-implies-RH result are preserved.

Draft status stays DRAFT_NOT_ACCEPTED. Root must separately inspect projections,
accept the exact scope, write final release/acceptance records and portable
REPRODUCE.md/scope documentation, integrate maps/state, and perform the existing
focused publication checks and authorized commit/push. No verifier, formal
source inventory, registry, canonical file or release is changed here.
