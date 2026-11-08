# V288 minimal build-admission plan — not executed

This is a proposed subsequent phase, not authorization to execute it. The
initial dispatch permits source preparation only. No native Lean installation
exists in the reported host setup; do not install one or invoke Docker during
this phase. The existing V287 check.py and shared axiom parser remain unchanged.

## Resource admission before any compiler/checker

1. Root and coordinator must admit a separate bounded build phase and record
   the frozen input hashes, actor, task, output ownership, resource evidence and
   exact command. Repeat both driver and check-write guards before each write.
2. Propose one serial, CPU-only build family: one foreground Linux/arm64
   container, one active Lean process, one CPU, 10 GiB container memory,
   no swap, no network and no image pull. Pin image
   `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
   Docker flags: `--pull never --network none --platform linux/arm64
   --cpus 1 --memory 10g --memory-swap 10g`; no detach or restart policy.
   Use `lean -j1` and one thread for any numerical/thread-pool environment.
   The proposed whole-family ceiling is 16 GiB, including at most 6 GiB of
   measured Docker VM/daemon and supervisor overhead beyond the container cap.
   This ceiling is a proposal, not an established bound.
3. Before launch, root must identify the actual Docker backend, its process/VM
   and container resource accounting, other live allocations and headroom.
   Establish that the entire family fits the proposed ceiling and that all
   cooperating workloads combined remain at or below the protocol's 90 GB
   bound, reconciling byte units. If the VM overhead or whole-machine budget
   cannot be established, do not launch. Do not silently raise either budget.
   Host descendant RSS alone does not account for Docker containers or VMs.
4. Use the shared `rh_collab.py run` reservation and legacy GPU lock for this
   CPU job. Proposed wrapper parameters are `--memory-gb 16 --threads 1`,
   with the exact admitted actor and candidate workspace. Confirm the wrapper's
   byte interpretation against the approved budget. There is no polling,
   automatic retry or fallback launch when the slot is occupied.
5. Docker admission also needs a recorded container identity and cleanup path:
   keep the client attached, record the CID under the owned output directory,
   monitor container usage independently of host telemetry, enforce a 600-second
   whole-family deadline, and stop the container on deadline, interruption,
   compiler failure or resource breach. Verify the container and all compiler
   work have stopped, collect final resource evidence, remove only that
   container, and establish VM/CPU memory headroom before reservation release.
   Uncertain cleanup leaves the slot blocked under the protocol. An untracked
   foreground Docker client is not a sufficient job-supervision plan.

The resource/admission wrapper and V288-specific checker have not been authored
or run here. Root must resolve this Docker supervision gap before any build.
No production/LP/numerical budget is requested by this plan.

## Smallest source-matched compile batch

Use a fresh, previously nonexistent directory inside the assigned candidate,
for example `build-author-001/`, with fresh `objects/` and logs. No frozen
release, source tree or existing object directory is writable. Read-only mount
the worktree and mount only this new output directory writable. Record all
mounts, environment, commands, wall/user time, peak memory and exit codes.

Verify Lean 4.28.0, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, the
`lean-toolchain`/`lake-manifest.json` hashes in README, each locked dependency
HEAD and clean dependency tree. Use the pinned image's matching Mathlib/core
libraries only. `LEAN_PATH` begins with the new `objects/` directory, followed
only by those verified dependency library paths; no old project objects.

Compile these three targets sequentially, stopping at the first nonzero exit:

| Order | Source, relative to worktree | Fresh object |
| --- | --- | --- |
| 1 | `research/candidates/v287-twisted-localization-bound/TwistedLocalizationBound.lean` | `objects/TwistedLocalizationBound.olean` |
| 2 | `research/candidates/v288-endpoint-mass/EndpointMass.lean` | `objects/EndpointMass.olean` |
| 3 | `research/candidates/v288-endpoint-mass/EndpointMassAudit.lean` | `objects/EndpointMassAudit.olean` |

Use the verified Lean executable with `-j1 -o <fresh object> <source>`, with
each source's parent as its working directory, matching V287's source-build
convention. Rehash each source immediately before and after compilation.
The frozen V287 source must match
`1765cf640282c747f1e62d94ba6fa4df33e1995ce082a7bb3459bf6dc9d580c6`.
Its new object is the sole V287 object available to the V288 import. The first
two defining-module logs must be empty. Keep the audit's full unfiltered log.
Use default proof limits; no proof-limit options, admissions, custom axioms,
native proof shortcuts or executable replacements for kernel proofs.

## Checker acceptance, retaining the existing verifier

The frozen V287 `check.py` cannot check a V288 unit: its exact target, import,
packet and output-path assertions are V287-specific. Do not edit it, relax it,
or present its historical PASS as this build's result. A separate scoped V288
driver/checker must implement the same fail-closed source/object/log checks
plus the following V288 requirements. Import the unchanged shared
`tools/axiom_records.py`, pinned in README; preserve its allowed set
`{propext, Classical.choice, Quot.sound}` and its record-preserving parser.

- Match the five definition bodies and both exact endpoint signatures against
  the pinned INTENDED_STATEMENT.md, with only whitespace normalization. Verify
  the namespace and the sole mathematical import `TwistedLocalizationBound`.
- Inventory all constants whose defining module is `EndpointMass`, including
  generated/private names. The nine explicitly authored declarations are
  listed in README; generated counts must come from the compiled environment.
- Require nonempty, unique `V288_DECL` and `V288_MODULE` records, identical
  coverage and defining module `EndpointMass` for every owned constant.
- Parse the complete audit log, preserving multiplicity. Require exactly one
  transitive axiom record for each inventoried constant and no extras:
  compare sorted record-name lists to the unique inventory, and separately
  require record count equal to inventory count. Do not first convert records
  to a dictionary or a set. Any disallowed transitive axiom fails the check.
- The audit deliberately contains no additional `#print axioms` pass. Its
  single `collectAxioms` traversal per owned constant is the authoritative
  record. `#check`/`#print` outputs expose public types, intended definitions
  and imported supplier types without duplicating those records.
- Verify the unique direct-dependency inventory and defining modules. Allow
  only the source-matched `TwistedLocalizationBound` plus the pinned standard
  library roots accepted by V287: Mathlib, Init, Lean, Std, Batteries, Aesop,
  Qq and Plausible. Inspect every actual V287 supplier in this list. Do not
  substitute an upstream axiom list for the transitive owned-constant audit.
- Retain V287's forbidden-token check on mathematical sources, not merely
  selected endpoints. Reject unexpected imports, missing outputs, compiler
  warnings/errors, changed source pins and incomplete audit logs.
- Record fresh source/object/log SHA-256 triples, tool/checker/parser hashes,
  exact toolchain/dependency identities, all resource evidence and status in
  the new build evidence. No historical hash or validator is refreshed.

Only after this batch and checker pass should root freeze an author candidate.
A fresh non-author reviewer must independently inspect the intended objects,
all hypotheses, multiplicities, constant and supplier dictionary; rebuild the
three targets in a different fresh directory; rerun the unchanged acceptance
checks; compare sources, object identities where deterministic, full logs and
all axiom records; and return an explicit Lean/scope verdict. Release and
canonical proof promotion remain root/coordinator work after that verdict.

This task ends at the uncompiled-source handoff. It starts no successor job.
