# Lean resource limits after the 2026-09-06 OOM

The user explicitly limited Lean to **two workers**, including workers spawned by
dependency regeneration. Preserve this limit when restoring or assigning agents.
The user subsequently clarified that a worker may use more than 2 GiB; the OOM
problem was many simultaneous workers. The default per-worker cap is **4096 MiB**.

On 2026-09-13 the user updated the active ceiling to either **two Lean
processes at 6144 MiB each** or **one Lean process at 12288 MiB**. Never exceed
12288 MiB total. Preserve single-owner coordination: do not overlap an MCP
worker with command-line Lean, and use the second 6144 MiB lane only for two
independent selected-file checks whose dependencies are already cached.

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
- On 2026-09-13 the user authorized one **single serialized Lean process up to
  12288 MiB** for the Anthropic FLT incorporation. This is a memory ceiling for
  that one compiler lane, not permission for parallel Lean jobs, a full project
  build, dependency regeneration, or an unbounded retry. The local adapter
  already passed at 6144 MiB, so use 12288 MiB only if the direct FLT port needs
  it.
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

## Reuse before new machinery

The user reiterated on 2026-09-06 that the corpus already contains many of
these approaches and asked us to avoid reinventing their work.

- Before proposing a new route or adapter, consult `ASSET-INVENTORY-2026-09-06.md`
  and the relevant saved experiment results, then search for the exact formula,
  hypotheses, and normalization under older names. Include
  `thesis_final/experiments/sage/ch14_number_theory`, `ch13_engagements`,
  `fresh_derivation`, and the older `14_number_theory/rh_proof` tree when relevant.
- Reuse an existing theorem or experiment when it answers the current question.
  Describe a new interface as an adapter or reexport when that is what it is;
  counts of audited declarations are not counts of new mathematical results.
- In particular, consult experiments `094_form_dictionary`,
  `070b_positivity_transport`, and their `_out` records before proposing another
  graph-square/Weil or inverse-compression comparison. Read the measured results,
  not only the script's interpretation text. Do not repeat a large experiment
  if the saved receipt already answers the same question.
- For continuum-prime or Lévy work, read Chapter 16's `175b` offset correction,
  registered `175c` partial-summation test, and `255_levy_energy_identity` first.
  The current provenance audit is `verification/September06PolyaExteriorReview.md`.
  Preserve the old ledger's warning that payment estimates did not remove its
  RH-equivalent confinement hypothesis.
- Keep a precise statement of what remains unmatched: the map, norm, domain,
  constants, or remainder estimate. A nearby theorem or numerical match does
  not justify silently adding that missing statement as a hypothesis.

## Connect the existing RH bricks before assigning a new proof

The user's clarification on 2026-09-06: RH is the target; SpherePacking and
other libraries remain available as mathematical inputs. Do not confine the
search to Pólya, and do not turn it into an unrelated physics inventory.

- Use current definitions, theorem statements, bodies, and axiom receipts as
  the present inventory. `proof.md` and older ledgers explain the journey and
  candidate provenance; they do not override newer code or checks.
- Search ignored source trees explicitly (`rg --hidden --no-ignore` with
  cache/build exclusions). `lean_clean`, older RH copies, and vendored source
  can otherwise disappear from a default search. Compare toolchains and byte
  duplicates before proposing a port.
- Absence from RHClose is not absence from the active project. Import existing
  RiemannHypothesis, ClassicalRH, SpherePacking and PNT declarations directly
  when they suffice; do not add a wrapper merely to relocate a name.
- Map inputs to outputs before claiming a missing bridge. In particular,
  existing Weil certificate sign conclusions already feed the weighted Pólya
  gap via `polya_mul_isWindow` and `weilForm_polya_mul_nonneg_iff_gap`.
  A new comparison of norms is needed only when actually transporting
  intermediate quantitative constants between different spaces.

Current connection map: `RH-BRICK-CONNECTIONS-2026-09-06.md`. Its source census
is a navigation index, not a claim that every theorem was checked.
