# V298 independent rebuild and axiom audit

**Status: SOURCE PREPARATION ONLY.** Nothing here has been executed. It needs:
- source review of these files;
- the D1 author-input hashes (now pinned) and the D2 workspace (decided: `R/review`), both reviewed with this package;
- Codex's root process copying the five reviewed files and the plan, byte-identically, into `R/review` (the reviewer does not write there);
- execution admission through `rh_collab`.

The author is a fresh nonauthor `rh:reviewer` (Claude, parent session `a3ae392c-6f20-483a-90bf-fe50c31b6c1b`). Its source review is `/private/tmp/claude-501/-Volumes-data-Projects-motu/a3ae392c-6f20-483a-90bf-fe50c31b6c1b/scratchpad/v298_source_review/REVIEW.md`, sha256 `46bfdc13…e283`. Every hash these files depend on is pinned in `REBUILD_PLAN.json`. This README carries no hashes of its own, so that the plan can pin it.

## Directory and files

`D = /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review`

D is the D2 runtime destination, decided by Codex. The files are authored and frozen in the reviewer scratchpad (`/private/tmp/claude-501/-Volumes-data-Projects-motu/a3ae392c-6f20-483a-90bf-fe50c31b6c1b/scratchpad/v298_rebuild`). Codex's root process copies them to D byte-identically. The runner and finalizer refuse to run from any directory other than `review_dir`, so they cannot run from the scratchpad copy. D is inside `/Volumes/data/Projects/motu`, so every write is gated by the author parser's `gates()`: the driver check and `rh_collab check-write`, with host `codex` and `gate_session`. The run must therefore be launched by that Codex driver session. The source-review pin stays at its scratchpad path, which the run must be able to read. The final semantic `REVIEW.md` must likewise be placed in D by Codex's root copy before `finalize_review.py` runs.

| file | role |
|---|---|
| `REBUILD_PLAN.json` | Pins, author inputs (D1), budgets, expected counts, required surface and endpoints, scope |
| `rebuild.py` | One fresh build and audit (`--finalize-only`, `--preflight`) |
| `ExpectedSurface.lean` | Literal objects and endpoints, checked by `rfl`, by typed restatement and by a syntactic `run_cmd` check of the main theorem |
| `ExpectedAudit.lean` | Independent exactly-once enumeration of all compiled constants, with their transitive axioms |
| `finalize_review.py` | Turns the evidence into `VALIDATION.json`/`RECEIPT.json` after the final semantic `REVIEW.md` |

## Inputs

**Fixed inputs** (re-hashed on every invocation, as `input_pins`). R is `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1`.
- `R/AUTHOR_BUILD_PLAN.json` `79c2c319…9835` (author r2: 38 modules, 120 pins, 15 external imports, 1800 s)
- `R/SOURCE_PREPARATION.json` `8bdc2358…37e8`
- `R/audit_schema.py`
- `R/author_build.py`
- `R/finalize_evidence.py`
- `R/ProjectedAudit.lean`
- the source review

Through the author parser's `check_pins`, the runner also re-hashes:
- all 120 author pins;
- the 22 prepared files;
- the native Lean binary;
- the native dependency inventory files.

**Author inputs (amendment D1, now pinned; no pending hash remains).** The plan's `pending_author_inputs` pins four files, each `filled_by_reviewed_amendment`:
- `R/evidence/AUTHOR_AUDIT.json`
- `R/run/BUILD_RECORDS.json`
- `R/AUTHOR_FREEZE.json`
- `/Volumes/data/Projects/motu/lattice-graph/research/novel-V298-projected-reader-formalization-2026-11-07/AUTHOR_TERMINAL.json` (hash only)

`rebuild.py` and `finalize_review.py` re-hash every one and refuse any mismatch, or any entry not marked filled.

`AUTHOR_FREEZE.json` gets further checks:
- its header must match: status, workspace, scope, the allowed set and `no_acceptance_claim`;
- every file in its map is re-hashed (sources, run logs, objects, launch copies, evidence);
- its map must contain the pinned AUTHOR_AUDIT and BUILD_RECORDS hashes;
- its `counts` must equal the audit `counts` and the re-parsed inventory sizes (823 owned, 823 axiom records, 1635 direct, 38 modules).

**Tokens.**
- The runner strips `RH_COMPUTE_TOKEN` from the Lean child environment.
- It refuses to write any JSON with a `*token*` key, or any byte string or value that contains the reservation token.
- It copies no author `BUILD_CONTEXT` or raw records into its own outputs.

Through the hashes recorded inside `AUTHOR_AUDIT.json`, the runner also checks three author files: `R/run/BUILD_CONTEXT.json`, `R/run/AUTHOR_BUILD_PLAN.json` and `R/run/SOURCE_PREPARATION.json` (the immutable launch copies). Following the accepted V295 runner, it also requires `direct_identities(AUTHOR_PLAN, author["builds"], re-parsed direct constants) == author["direct_module_identities"]` and fails closed if the key is missing. A read-only replay found 307 = 307 equal.

## Command (absolute paths, explicit cwd; only after admission)

Read-only preflight. It needs no wrapper, writes nothing and never runs Lean:
```
cd /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review && /Library/Frameworks/Python.framework/Versions/3.13/bin/python3 -I -B /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review/rebuild.py --preflight
```

Admitted build, by the Codex driver session. First run `rh_collab.py status`:
```
cd /Volumes/data/Projects/motu && /Library/Frameworks/Python.framework/Versions/3.13/bin/python3 /Volumes/data/Projects/motu/tools/rh_collab/rh_collab.py run --host codex --session 01a18975-991e-7943-af13-3845a7477801 --task v298-independent-rebuild --workspace /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review --memory-gb 16 --threads 1 --input /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review/REBUILD_PLAN.json -- /Library/Frameworks/Python.framework/Versions/3.13/bin/python3 -I -B /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review/rebuild.py
```
The wrapper starts the child with cwd = `--workspace` = D. `rebuild.py` requires `os.getcwd() == D`, `RH_COMPUTE_MEMORY_BYTES=16000000000`, `RH_COMPUTE_THREADS=1` and an `RH_COMPUTE_TOKEN`.

**Child lifecycle.**
- The remaining budget is validated before any Lean process starts.
- `child = None` is set before each `Popen`, and `Popen` and `wait` sit inside a try whose `except`/`finally` call `reap_child()` (terminate, wait 5 s, kill).
- The alarm and signal handler `stop()` also calls `reap_child()` before aborting.
- `alarm(1800)` cannot fire during a child launch: launch requires more than 61 s of budget left.

Metadata-only finalization. It never runs Lean. Use it only after a reviewed correction:
```
cd /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review && /Library/Frameworks/Python.framework/Versions/3.13/bin/python3 -I -B /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review/rebuild.py --finalize-only
```

Receipt. This runs after the final semantic `D/REVIEW.md` exists:
```
cd /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review && /Library/Frameworks/Python.framework/Versions/3.13/bin/python3 -I -B /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v298-projected-reader-r1/review/finalize_review.py <sha256 of D/REVIEW.md>
```

## What the build does
1. Runs the static checks:
   - all pins are re-hashed;
   - the runner screens itself;
   - the module-key sets for modules, dependencies and imports are exactly equal;
   - the topological order is checked independently;
   - every source's exact `import` header is checked against the plan's `imports`, for all 40 modules;
   - the external imports are exactly the 15 Mathlib modules;
   - `LEAN_PATH` roots must lie only in the frozen native workspace, with no candidate objects on it.
2. Checks the author evidence:
   - the audit's `builds` equal `BUILD_RECORDS.json`;
   - provenance hashes match;
   - the current author plan's `modules`, `project_dependencies`, `imports`, `scope`, `library_paths`, `lean`, `lean_sha256`, `budgets`, `pins` and `preparation` equal the immutable launch copy;
   - every author source, object and log re-hashes;
   - all logs are empty except `ProjectedAudit`;
   - the author raw audit is re-parsed and must equal its structured records.
3. Refuses if `run/` or `evidence/` exists, then copies the plan and author plan into `run/launch/`.
4. Compiles the 38 author modules in author order, then `ExpectedSurface`, then `ExpectedAudit`.
   - Each compile is `lean -j1 -o run/objects/<M>.olean <source>` with cwd = source dir and default limits.
   - `LEAN_PATH` is fresh: `run/objects` plus the frozen native library roots. Inherited `LEAN*` variables are dropped.
   - `child = None` before each `Popen`. The per-child timeout is the remaining wall budget minus 60 s, under a whole-run `alarm(1800)`. On timeout or a signal the child is terminated, then killed.
   - The run stops at the first failure and keeps its log.
5. Finalizes (see the pass criteria) and writes `evidence/INDEPENDENT_BUILD.json`.

## Pass criteria (all required)
- **Builds:** all 40 fresh compiles return 0, and every source hash is unchanged during its compile.
- **Author identity:** for the 38 author modules, the fresh source, object and log hashes equal the author's.
- **Logs:** every log is empty except `ProjectedAudit` and `ExpectedAudit`. `ExpectedSurface` must be empty. No log contains `sorryAx`.
- **Fresh `ProjectedAudit` log:** re-parsed with the pinned author grammar, it equals the author's structured inventory (owned records, axiom records, direct constants, per-module counts).
- **Harness, candidate block:** `ExpectedAudit`'s candidate block equals that inventory exactly. It enumerates every constant whose defining module is one of the 14 owned modules, including private, auxiliary and generated ones, with exactly one transitive `collectAxioms` record each.
- **Harness, own block:** the harness block likewise covers `ExpectedSurface` and contains every required surface name.
- **Axioms:**
  - every axiom list is ⊆ {propext, Classical.choice, Quot.sound}, and the allowed set is asserted to be exactly these three;
  - `sorryAx` is forbidden in the plan, in Python and inside the Lean harness, which raises a hard error on any non-allowed axiom.
- **Surface:**
  - main theorem: `riemannHypothesis_of_projectedTwoWidthBound : ProjectedTwoWidthBound → RiemannHypothesis`, checked syntactically (its sole hypothesis and root Mathlib conclusion), by typed restatement, and in unfolded form;
  - `ProjectedTwoWidthBound` is a closed `Prop` and is `rfl`-equal to the literal ∀ε>0 ∃C X0 ∀x≥X0 statement;
  - literal `rfl` checks: `Dtilde`, `ktilde`, `b`, `ell`, `logMean`, `variance`, `blk`, `kW`, `f = Λ − 1`, `kappa` with A/L/mean/V/B/beta, `M`, `D`, `Y`, `cutY`, `mellinReader`, `correction`, `productContinuation`, `vonM`, `lowerColumn`, `fullWeighted`, `C0`/`B0`/`M0`/`J0`, `h_E`/`P_E`, `E`/`Q`, and Mathlib `RiemannHypothesis`;
  - typed endpoints: combined 13·C0 bound, descent, variance positivity, pointwise and reader errors, D·M identity, `common_zero` on the open band, entireness, product/LSeries identity, holomorphy, and the multiplier-continuation endpoint.
- **Required owned endpoints:** present with the expected defining modules.
- **Direct identities:** the union of candidate and harness directly used modules resolves to fresh project builds, or to frozen native source/object identities.
- **Upstream policy:** `OriginalMellinRH` is upstream. Its used dependencies are covered transitively through the owned constants' `collectAxioms` records, the main theorem among them. Its unused legacy endpoints (`Generations.riemannHypothesis_of_twisted_bound`, `Generations.false_of_twisted_bound_vonMangoldt`) are **not enumerated as owned**. They must not appear as direct constants of any owned or harness constant.

## Failure semantics
- **No retry, ever.** An existing `run/` or `evidence/` means refusal, and the first failure and its log are kept.
- **Changed harness:** if a harness source must change after a failure, write a separately reviewed continuation script, in the style of V295 `continue_audit.py`. It recompiles only the changed module and keeps every successful record.
- **Metadata-only failure:** a failure in finalization, parsing or JSON checks after all compiles returned 0 is repaired by a reviewed correction plus `--finalize-only`. Unchanged sources are never rebuilt. `INDEPENDENT_BUILD.json`, `VALIDATION.json` and `RECEIPT.json` are never overwritten; a correction writes to a reviewed new evidence location.
- **Author evidence:** if any pinned author input is missing or drifts, or if the freeze map drifts, the run refuses before creating anything.

## Safety screen
- **No network:** the runner uses no network modules, no `shell=True` and no `os.system` (self-screened at runtime). Lean is the only child.
- **No downloads or changes:** nothing is downloaded, and no cache, toolchain or Mathlib file is modified. No `set_option`/`maxHeartbeats` appear in either harness module; default limits are used.
- **Writes:** only below `D/run` and `D/evidence`, all checked by `guard()`. Files are created with `xb` / no-overwrite, except the incrementally updated `run/BUILD_RECORDS.json` and `run/BUILD_CONTEXT.json`.
- **Bytecode:** `sys.dont_write_bytecode` and `-B` stop the author parser from leaving `__pycache__` in R.
- **Budgets:** 1800 s wall, 16 GB, `-j1`, shared cap 90 GB (equal to the author r2 budgets). The wrapper enforces the memory limit and the runner checks the env.

## Not claimed
- No fresh Mathlib rebuild. Native identities are trusted at the pinned inventory.
- No promotion. This evidence plus a final semantic `REVIEW.md` support root acceptance only at the plan's `author_scope`.
- `ProjectedTwoWidthBound`, the signed lower-column law, the original TwoWidthBound, S/I and RH itself all remain unproved.
