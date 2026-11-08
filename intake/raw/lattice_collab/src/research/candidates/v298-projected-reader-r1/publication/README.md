# V298 publication metadata preparation

`prepare_publication.py` is an unexecuted metadata-only proposal preparer. It
reuses the frozen V298 parser and existing `lean-full-check.log`; it does not
invoke Lean, touch objects/caches, run a corpus audit, access the network, stage,
accept a claim, or edit current state. It adapts the accepted V295 publication
record shape for the unchanged `tools/verify_current_proofs.py`.

Root must first have final independent `review/evidence/VALIDATION.json` and
`review/REVIEW.md` with their exact hashes, plus the actual mathematical author
identity. The final receipt and independent build must exist and agree. Run
only after root reviews this script and the final independent evidence:

```sh
python3 -I -B research/candidates/v298-projected-reader-r1/publication/prepare_publication.py \
  --validation-sha256 FINAL_VALIDATION_SHA256 \
  --review-sha256 FINAL_REVIEW_SHA256 \
  --author 'ACTUAL MATHEMATICAL AUTHOR IDENTITY'
```

The preparer checks driver and exact write authority, writes only new files in
this directory, refuses overwrites, and keeps the original author freeze, raw
audit, compatibility log and final reviewer evidence unchanged. It records
historical object hashes as omitted outputs without opening those objects.
Absolute native paths inside original evidence remain historical provenance;
they are not advertised as portable replay commands.

Outputs are portable `FREEZE.json`, `AUTHOR_BUILD.json`,
`REVIEW_VALIDATION.json`, `SOURCE_REVIEW.md`, `ROOT_ACCEPTANCE_PROPOSAL.json`,
`RELEASE_PROPOSAL.json` and `PROJECTION_RECEIPT.json`. The freeze has only inputs
and the exact copied source-review bytes; it excludes the adapters and proposal
records to avoid circular hashes. Author targets have an `Audit` alias with
the existing derived log and separate raw-log identity. Ordered declarations
and axiom records come from the frozen parser and must equal the fresh review.

Draft release status is deliberately `DRAFT_NOT_ACCEPTED`; its proposed future
status is `lean_verified` for the scoped theorem unit. It cannot be registered
as-is. Root must independently review the projections, explicitly accept the
stated scope, write final acceptance/release metadata, add a portable
`REPRODUCE.md` and reader-facing scope document, then update maps/state and run
the existing gates against the focused staged tree. Refresh only newly created
publication metadata affected by those additions, never immutable evidence.

The unconditional combined estimate and the conditional implication
`ProjectedTwoWidthBound -> RiemannHypothesis` remain distinct. H is open; no
unconditional RH, separate summand estimate, original TwoWidthBound, S or I is
claimed. This preparation is not independent mathematical acceptance.
