# V288 checker source handoff — unexecuted

`check.py` is a source-only engineering draft, not a checked Python program,
Lean build, axiom-audit PASS, independent review or mathematical result.
Its SHA-256 is
`6c7ec824aa73fbfb912bfaebe4d2b087452cb1500d1be55984ec3e08e3b38647`.
This note's hash is returned separately to root; no self-referential manifest
is used. The existing four-file `SHA256SUMS` source snapshot is unchanged.

Worker: `/root/v288_checker_preparer`. Exact assigned task:
`lattice-graph/research/novel-V288-endpoint-mass-2026-11-07/CHECKER_TASK.json`,
SHA-256 `d5a639d5b6758e77e77468cda93e4e146df310df6996ff9579db435b7a322bb8`.
Coordinator/root authorized only these two new files. Before every write,
the prescribed driver and path-specific check-write commands returned exit 0
for Codex session `01a18975-991e-7943-af13-3845a7477801`, driver revision 5.
No worker, grant, compute reservation, container or successor job was created.

Read the project instructions, focused current workflow/coordination state,
desert-RH skill and proof-release requirements, exact task and intended surface,
candidate README/build plan/mathematical/audit sources, collaboration protocol,
the 262-line frozen V287 checker and unchanged axiom parser. Reused root's
106-manifest/8,460-unchanged-file recovery checkpoint. Source reads, the mandatory
write guards, text edits and SHA-256 hashing were the only performed operations.
No checker invocation, syntax/import execution, test, validator, Lean, Docker,
runtime load or numerical experiment occurred. Root's resource preflight is
reported evidence, not a preflight performed by this worker.

## V2 narrow source correction — awaiting fresh review

Independent source-only V1 review returned FAIL because the raw command scan
matched Markdown headings inside both defining modules' doc comments. The
review record is project-relative
`lattice-graph/research/novel-V288-endpoint-mass-2026-11-07/review/CHECKER_SOURCE_REVIEW_V1.json`,
SHA-256 `ebc9a304d2d9ea1b151592e61e89ee0f9cf6ff7782a611eb712ef7a49439a2c3`.
Root preserved V1 checker `0934613a444f953cd3571d0757519d81702204a774a89439193e5ab90faa5524`
as `review/check-v1-0934613a.py` and V1 notes as `review/CHECKER_NOTES-v1.md`
under that same research packet. Those snapshots were not edited.

V2 adds only `mask_lean_comments` and routes the existing command scan through
it. The scanner replaces comment characters with spaces while preserving CR/LF
and all executable text. It handles nested `/- ... -/` block comments and `--`
line comments, respects normal quoted strings and backslash escapes, and rejects
unterminated block comments/quoted strings. Comment delimiters inside strings
are retained as string contents. It is a scanner for the pinned source shape,
not a general Lean parser. The raw forbidden-token check and all mathematical,
audit, supplier, pin, resource and build acceptance checks are unchanged.

The reviewer separately noted that generated `DesertTargetAudit.V287.blk.eq_1`
might occur in the fresh direct inventory. This remains UNVERIFIED. No supplier
coverage was weakened and no audit or pin was preemptively changed. If the
actual admitted audit exposes that dependency, it must fail closed until a
separate reviewed audit/pin revision supplies its compiled inspection.

Only source reads, guarded edits, textual diff inspection and hashing were
performed for this correction. No execution, syntax check, import, test, Lean,
Docker or validator ran. Fresh independent diff review and all execution gates
below remain pending; this correction makes no PASS claim.

## Acceptance implemented in source

- Hard pins cover the frozen V287 mathematical source and checker, V288's
  two Lean files and existing metadata snapshot, intended statement, task,
  locked manifest/toolchain and shared parser. Before/after hashes are retained.
  There is no pin-bypass option. A later mathematical/audit/task revision needs
  a deliberate new reviewed pin; a mutable task status must not silently
  invalidate this frozen input. Do not refresh historical hashes to pass.
- The five complete definitions and two complete target signatures are
  extracted from the pinned intended Lean block and compared with whitespace
  normalization only. Comments are removed solely to delimit the declarations;
  bodies, symbols, hypotheses and types are not rewritten. Namespace, exact
  authored declaration names and sole imports are checked.
- V287's forbidden-token expression is retained on both mathematical modules,
  with no command directives allowed there. The audit is separately pinned;
  its single `collectAxioms` pass and public/definition inspection commands are
  checked. V287 is compiled as a defining module only, producing no axiom pass.
- Exactly three sequential fresh targets use `lean -j1` at default proof
  limits: frozen `TwistedLocalizationBound`, `EndpointMass`, then
  `EndpointMassAudit`. The first two logs must be byte-empty. Full log bytes
  are retained without stripping. Nonzero exit, missing object, diagnostic,
  changed source, stale shadow object or unexpected output fails the run.
- The compiled owned inventory includes generated/private constants by module.
  Nonempty unique `V288_DECL` and `V288_MODULE` records must agree exactly and
  name `EndpointMass`. All nine authored names must occur. Generated counts
  are obtained only from the compiled environment, never guessed in source.
- The unchanged `tools/axiom_records.py` is imported only after its hash has
  passed. Both axiom-record count and sorted record-name list must match the
  unique owned inventory before any dictionary/set transformation could discard
  multiplicity. The only permitted axioms remain `propext`, `Classical.choice`
  and `Quot.sound`. No extra endpoint-only `#print axioms` pass is introduced.
- Direct dependency records are nonempty and unique, exclude owned constants,
  and permit only fresh `TwistedLocalizationBound` or roots Mathlib, Init,
  Lean, Std, Batteries, Aesop, Qq and Plausible. Every actual V287 supplier
  must have a compiled type inspection. All authored types and five printed
  definitions must appear in the unfiltered audit log.
- Lean 4.28.0 at commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, clean
  locked dependency trees/HEADs before and after, executable hashes, dependency
  search paths, direct-module source/object hashes, and every fresh
  source/object/log triple are recorded in the fresh `BUILD_RESULT.json`.
  `LEAN_PATH` begins with fresh objects and then verified image dependency
  libraries only. The compiler's matching core prefix supplies core modules.

The following preservation hashes were reread after preparing the checker:

| Existing file | SHA-256 |
| --- | --- |
| V287 `check.py` | `2eb4b436607266993c1f35d463185f3634e311d9cb6cfa06529e5a2af9552dd7` |
| shared `tools/axiom_records.py` | `4d1ff02e9a18eb1b21fe8443577a24aaabac57140e5f08dde715ac8b8657a5b4` |
| `EndpointMass.lean` | `9750b12672806f4913c1630207d737aa2f60d098ef08027f8dd4c215ea7723ca` |
| `EndpointMassAudit.lean` | `f9c92ab2c630e7e8b500360a36a1e8e5d383527d39229e518d0f65606cf1284b` |

No existing mathematical source, shared parser, frozen V287 checker, audit or
canonical record was edited. Only the two assigned V288 engineering files changed.

## Factual admission interface for the separate controller

There is no host build mode, Docker launcher or controller implementation in
this artifact. The only supported execution surface is the already admitted,
offline Linux/arm64 image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
The checker refuses missing `--inside-image`, non-Linux/arm64, absent Docker
marker/image snapshot, non-loopback network interfaces, writable input mounts,
wrong input identities or missing factual admission evidence. These are
fail-closed cooperative checks; the external controller establishes the actual
image/container identity from Docker inspect. An admission string is not an
independent attestation of that identity or permission to launch.

The root-owned read-only admission JSON uses schema `v288-build-admission-1`:

| Key | Exact content |
| --- | --- |
| `schema` | `v288-build-admission-1` |
| `image` | Pinned image digest above |
| `checker_sha256` | Exact reviewed checker hash |
| `input_sha256` | Exact `PINS` mapping as literal data, including `repo:` and `project:` keys; prepare without importing this unexecuted checker |
| `output_relative` | Exact worktree-relative fresh `research/candidates/v288-endpoint-mass/build-...` |
| `actor`, `task` | Actual admitted actor/session and task identifiers |
| `reservation_token` | Actual shared wrapper reservation token |
| `controller_identity` | Actual supervisor identity and durable evidence reference |
| `container_id` | Actual full 64-hex Docker container ID |
| `limits` | Object with exactly the five entries below |
| `external_resource_evidence` | Nonempty list of distinct read-only `{ "path": "<absolute-container-visible-path>", "sha256": "<exact-hash>" }` evidence records |

The `limits` object is exactly:

```json
{
  "container_memory_bytes": 10737418240,
  "container_swap_bytes": 0,
  "cpu_count": 1,
  "family_memory_bytes": 17179869184,
  "whole_family_seconds": 600
}
```

These are the build plan's proposed limits, not approved/measured capacity.
There is no invented owner-approval flag. External evidence must contain the
actual VM/backend and whole-machine accounting, unit reconciliation, headroom,
mounts, exact launch command and supervision/cleanup plan. The checker records
and hash-checks that evidence; root/controller independently judge its content.
The controller must bind/finalize the actual CID before releasing the checker
to execute, preserve it read-only thereafter, and never detach or leave an
unregistered container running.

The checker requires inspectable cgroup v2: finite memory cap at most 10 GiB,
zero swap, CPU quota at most one CPU, peak below 10 GiB, and no memory-limit/OOM
events. It records cgroup state and Linux per-target user/system/wall time,
peak RSS, exit codes, mounts, commands and compiler environment. Pool variables
are set to one; they are not a physical thread-count guarantee. One compiler
process is active at a time. The checker has a 570-second internal deadline
after initial source checks and stops/reaps its current Lean process on failure
or interruption. The external guardian owns the full 600-second deadline from
family launch, including source checks, Docker work and shutdown.

Container cgroup figures cannot establish Docker VM/daemon/supervisor overhead,
the proposed 16 GiB whole-family ceiling, combined <=90 GB protocol limit,
machine headroom or successful external cleanup. The reported Docker VM capacity
67,305,099,264 bytes (~62.7 GiB) and zero running containers do not establish
those obligations. Host descendant RSS cannot substitute for VM accounting.

## Exact conditional command and execution gates

After a separately reviewed controller and resource admission, use read-only
mounts of the worktree at `/repo`, project evidence at `/project`, and admission
evidence at `/admission`; bind only a newly created, empty candidate build
directory writable at its `/repo` location. Preserve the actual mount/command
identities in the controller evidence. The checker intentionally accepts this
empty existing mount point; no preexisting files or objects are accepted.

The inside-container command, **not authorized or run by this source task**, is:

```sh
python3 /repo/research/candidates/v288-endpoint-mass/check.py \
  --inside-image \
  --project-root /project \
  --admission /admission/v288-author-001.json \
  --output research/candidates/v288-endpoint-mass/build-author-001
```

No Docker command is supplied as an executable launch shortcut. Root must
first complete these separate gates:

1. Independent source review of this checker, audit, mathematical source and
   current pins. Syntax/runtime behavior remains entirely untested. Inspect
   cgroup-v2, image library/source layout and audit print formats; unsupported
   surfaces fail closed and require reviewed source changes, not bypass flags.
2. Resolve the VM/family accounting and resource-controller gap. Record a
   bounded admitted task, actor/output ownership and exact input hashes. Use
   shared `rh_collab.py run` reservation and legacy lock, with no busy-slot
   polling/retry. Reconcile its memory unit with 17,179,869,184 bytes and the
   protocol bound before selecting wrapper arguments. Repeat prescribed
   authority guards before writes as required by the canonical protocol.
3. Supervise a single attached, no-pull/no-network/no-swap/one-CPU container,
   with independent Docker usage monitoring, registered CID and full-family
   deadline. On any exit/failure/deadline/resource breach, stop and verify all
   compiler/container work, collect final evidence, remove only that container,
   and establish VM/machine headroom before reservation release. Uncertain
   cleanup leaves the reservation blocked; no automatic recovery is permitted.
4. Run the fresh three-target build and checker only inside that admitted
   family. A source/tactic failure requires preserving failure evidence and
   a new reviewed source/pin iteration; old validation artifacts stay frozen.
5. A checker PASS still has `external_finalization: PENDING`. The controller
   must create a separate final resource/cleanup record referencing the exact
   result/log/object hashes. Root then freezes the author candidate. A fresh
   non-author reviewer independently rebuilds all three targets into another
   fresh directory, repeats acceptance, checks intended objects/hypotheses and
   transitive audit, compares evidence and returns an explicit scope verdict.

This handoff closes only the assigned checker-source preparation. V288 remains
uncompiled and unverified. Signed control, growing-height implication,
TwoWidthBound, transfer and RH promotion are unchanged. No live job remains;
root/coordinator own all further admission, execution, review and release work.
