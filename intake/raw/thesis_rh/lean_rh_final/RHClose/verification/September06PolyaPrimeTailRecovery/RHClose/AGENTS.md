# Lean resource limits after the 2026-09-06 OOM

The user explicitly limited Lean to **two workers**, including workers spawned by
dependency regeneration. Preserve this limit when restoring or assigning agents.
The user subsequently clarified that a worker may use more than 2 GiB; the OOM
problem was many simultaneous workers. The default per-worker cap is **4096 MiB**.

- Assign one compiler owner. Run one command-line Lean process at a time; do not
  overlap it with Lean MCP elaboration. Other agents may read or prepare files.
- Use cached dependencies and direct selected-file checking, for example
  `LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 ...`. Save explicit `.olean`/`.ilean`
  outputs when downstream files need them. Use the 4096 MiB per-process cap;
  successful earlier 2048 MiB checks need not be repeated.
- For an isolated finite-count cell that exceeds 4096 MiB, the current root
  has authorized one serialized 6144 MiB retry after the failed process exits.
  No other Lean process or MCP session may overlap it. Record the exception,
  return to 4096 MiB afterward, and split further if 6144 MiB also fails.
- `PointSampleTransferObstruction` also has a task-specific 6144 MiB
  authorization: an import-only probe confirmed that the existing
  `BrandtTowerWitness` import exceeds 4096 MiB. Its serialized selected-file
  repairs and axiom audit may use 6144 MiB. Root's guarded MCP accepts
  `--memory-mb 6144` for this module; the default remains 4096 MiB.
- `WeightedWeilIdentity` and its isolated combined axiom/Gate audit may use
  6144 MiB, serialized. The import-only `LevyBilinear` probe failed at 4096 MiB
  (receipt `verification/September06WeightedWeilImportProbe.cli.json`). The
  smaller `WeightedJumpIdentity` was split to a narrow import and passes at
  4096 MiB. This exception also covers root's guarded MCP verification of
  the heavier module; no CLI/MCP overlap or dependency rebuild is allowed.
- The companion `MixedMellinControl`, `MixedWeilBridge`, and `PolyaMixedCutoff`
  modules share the heavy `ZeroSideForm`/`Assembly` environment. A 4096 MiB
  selected `MixedMellinControl` check failed before diagnostics; root authorized
  a serialized import-only confirmation and then 6144 MiB checks for these
  companions and their isolated axiom/Gate/MCP audits. Keep a single compiler
  owner and return to 4096 MiB for unrelated modules.
- Continuation modules importing the accepted Pólya cutoff/weighted Weil
  environment (`PolyaCutoffMoments`, `PolyaWeightedJumpLimit`, and their
  weighted-energy limit/identity assembly) may use the same serialized
  6144 MiB exception, including isolated axiom/Gate and guarded MCP audits.
  The import-only 4096 MiB failures above already establish this shared
  dependency cost. Do not rebuild those dependencies or start a second CLI.
- `PolyaPrimeEscape` may also use the serialized 6144 MiB continuation cap,
  including its guarded MCP audit. Its initial 4096 MiB selected check failed
  during import with `interpreter memory_exception` (receipt
  `verification/September06PolyaPrimeEscapeAttempt1.json`). Reuse the accepted
  `PhiPositivity`/`HankelTower` proof rather than duplicating positivity merely
  to fit the lower cap. Keep unrelated PNT/block/Abel checks at 4096 MiB unless
  an actual import failure establishes a separate need.
- Do not run `lake build`, a full Gate/project build, cache regeneration, or MCP
  `lean_build` during this recovery pass. Report missing dependencies instead of
  allowing automatic rebuilds to fan out. `LEAN_NUM_THREADS=2` alone is not a
  process-count limit.
- Root's task-local `verification/September06SafeLeanMcp.py` invokes the actual
  installed Lean MCP server with one normal file worker and one serial scratch
  worker. Its Lake guard disables dependency builds and supplies cached import
  paths and a memory cap. Use it only while no command-line Lean process runs.
  The desktop MCP server's global defaults have not been changed; do not assume
  ordinary MCP tool calls inherit this wrapper's limits.
- **Current MCP ownership: root only, through that script.** On 2026-09-06 an
  agent called the provided MCP tool directly; it rebuilt dependencies and
  exceeded the worker limit. Root terminated that build tree, verified no Lean
  processes remained, and obtained successful complete diagnostics and theorem
  checks through the guarded script. Agents must hand MCP checks to root and
  never call the provided Lean MCP tools during this recovery. CLI ownership
  must be handed back before root starts its MCP session.
- Large finite kernel computations should be split into smaller certificates;
  `decide +kernel` is allowed, `native_decide` / `decide +native` are not. Keep
  failed or interrupted runs distinct from successful verification receipts.
  Avoid further splitting solely to fit the superseded 2048 MiB cap.
- Preserve existing proof work and recovery snapshots. Every accepted public
  declaration needs complete axiom output using only a subset of `propext`,
  `Classical.choice`, and `Quot.sound`; no `sorry`, `admit`, or added axioms.

Current work and exact restart points are in `AGENT-RECOVERY-2026-09-06.md`.
