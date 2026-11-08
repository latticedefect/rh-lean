# V295 source-only author audit preparation

Status: prepared for independent source review; no new Lean/Python source has
been compiled, imported, syntax-checked, tested or executed. This is not an
acceptance freeze or proof promotion. The mathematical development handoff is
PHASE4_PROGRESS.json `df53c424b4a1043a86881622c832a04aeff3b7522d447f046c3b81fba7af7031`.
All15 final mathematical files are exact copies of the last successful source
snapshots recorded in the retained development journal. MATH_COPY_RECEIPT.json
records original paths and source/object/log hashes; original development is
untouched. The seven upstream source identities are absolute-path pins from
the accepted launch/rebuild records. Duplicate basenames are never used to
select another candidate's source.

The intended result is exactly `fullWeighted_abs_le`, `combined_reader_abs_le`
and `compensated_combined_reader_abs_le`: all real x>=256 and w=2 or4, bound
630*(1+log(4*x))^2, with the original convolution and complete lower column.
Neither summand is separately bounded. TwoWidthBound, signed every-height gate
control, uniform transfer and RH remain outside this claim.

New sources and differences from accepted V294 patterns:

- FullConvolutionAudit.lean imports the completed unit, prints literal objects
  and endpoints, and inventories all15 defining modules through Lean's compiled
  environment. Every owned constant, including generated/private constants,
  has exactly one collectAxioms record. External direct-used constants are the
  full union from every owned constant's type/value. Explicit module summaries
  allow independent module/count reconciliation. There are no extra endpoint
  `#print axioms` records and no mathematical assumptions in the audit.
- audit_schema.py rejects duplicate JSON keys, malformed or unmatched structured
  markers, duplicate/missing/extra declarations or axiom records, wrong defining
  modules and forbidden axioms. Allowed axioms are only propext, Classical.choice
  and Quot.sound. Counts derive from the compiled inventory. V294's counts66,
  631,116,112 and its9-module review shape are not reused. Full module paths
  resolve uniquely against explicit pinned native roots; source and object
  identities must both match PREPARATION's frozen inventories.
- author_build.py proposes one fresh topological22-mathematical/upstream-module
  build plus the author audit, using pinned native Lean4.28.0, default proof
  limits and -j1. Exact sources, commands, dependency objects, outputs and logs
  are retained. It requires rh_collab's16GB/one-thread token, refuses an existing
  run directory, observes a900-second alarm and does not retry. The manifest and
  plan used at launch are retained. No environment or wrapper control token is
  serialized into release evidence.
- finalize_evidence.py is metadata-only and reusable over those exact retained
  builds if metadata needs separately reviewed repair. It creates AUTHOR_AUDIT
  and a strict, bijective compatibility projection of owned/axiom records for
  the unchanged legacy verifier. `lean-full-check.log` is explicitly derived
  metadata; raw `run/FullConvolutionAudit.log` remains authoritative and retained.
  No shared, frozen or canonical verifier is modified.

Proposed later commands, only after independent source review and separate root
execution admission, from `/Volumes/data/Projects/motu`:

```sh
python3 tools/rh_collab/rh_collab.py run \
  --host codex --session 01a18975-991e-7943-af13-3845a7477801 \
  --task v295-author-final-build \
  --workspace .rh-worktrees/lattice-collab/research/candidates/v295-full-convolution-bound \
  --memory-gb 16 --threads 1 \
  --input .rh-worktrees/lattice-collab/research/candidates/v295-full-convolution-bound/SOURCE_PREPARATION.json \
  -- python3 author_build.py \
  > .rh-worktrees/lattice-collab/research/candidates/v295-full-convolution-bound/PRIVATE_WRAPPER_RAW.log 2>&1
```

The raw wrapper log is private and excluded from release. Resource proposal:
native CPU,900seconds,16GB,one thread,existing shared90GB cap; no GPU, Docker,
download, cache/toolchain mutation or parallel compiler. Root must run the
current driver/write/resource checks at admission. No live job exists.

Outstanding review questions: the new Lean meta logging and Python metadata
code need nonauthor source review before any execution; actual compiled
inventory/direct-module counts are unknown until the admitted run; successful
source review does not certify the mathematics. After the author run, root
freezes exact sources and evidence and requests one independent fresh25-module
review (15owned+7upstream+authorAudit+2independent harnesses) over intended objects.
Any compiler failure is preserved and returned for a new bounded admission,
with no automatic repair or retry. Accepted compiled Mathlib cache trust is
recorded literally; this plan does not rebuild Mathlib from source.
