# Brief for every Lean agent on the Brandt chain (2026-10-24)

Read this whole file before touching Lean. It says where the information is, how to use the Lean tools, and the rules.

## Where the information is

- **The map:** `openai-math/LIVE_PROOF.md`. §1–§3 OpenAI's proof, the sockets S1–S5 and every Bridge theorem; §7 the
  thesis's parts: §7.1 the slot, §7.2 the eleven bits, §7.3 the probe, §7.5 synthesis, §7.9 the assembled chain link by
  link with status, §7.10 the checklist (your work package is there, with its ID).
- **The Lean you build on:** `openai-math/lean/OAI/Bridge/BrandtTower.lean` (the tower: `ip`, `photon`, `cusp`,
  `ip_mulVec_left`, `ip_mulVec_split`, `pairing_bound`, `cusp_bound_all`, `cusp_norm_bound`, `toE`/`Op` transport to a
  Euclidean space, `Op_isSymmetric`, `Op_mapsTo_K`, `chebyshev_vec_bound`), `OAI/Bridge/BrandtProbe.lean` (the row
  family, `shortSum`, `RowSieve`, `DualRow`, `ProbeClauses`), `OAI/Bridge/CMWindow.lean` (`Level`, `LevelOf`),
  `OAI/Bridge/CMStripLevel.lean` and `CMStrip.lean` (`theta`, `completed`, `ThetaAux.mellin_theta_split`,
  `StripLevel`, `strip_tendsto`), `OAI/Bridge/ForceHalf.lean` (`PrimitiveContractAt`, `UniformCommonProbeAt`,
  `beta_le_of_probe_at`), `OAI/Bridge/HalfFill.lean` (`ProbePairAt`, `contract_of_probePair`, `idealCoeff_mask_self`).
  OpenAI's trunk is `OAI/NumberTheory/DirichletL/`; the signal is `Hecke/Signal.lean`, `β` is
  `Hecke/ZeroSupremum.lean`.
- **What the thesis says about the mechanism:** `research/notes/2026-10-24_thesis_brandt_cluster.md` (the Brandt split,
  Eichler metric, Ramanujan), `2026-10-24_bridge_brandt_files.md`, `2026-10-24_icosian_strand.md`; the Sage behind the
  fields in `research/side_sessions/local_5eddc4d7…/prolate_gate127/*RESULTS.md` and `research/sage_2026-10-24/`.
- **Search the Bridge before proving anything from scratch:** `grep -rn "<concept>" openai-math/lean/OAI/Bridge` and
  `lean_local_search`. Many lemmas exist already (119 Bridge files).

## The Lean MCP tools (lean-lsp), and how to leverage them

The server is configured for the project `openai-math/lean` (`lean/.mcp.json`). Line and column numbers are 1-indexed.
Use them in this order; they replace guesswork:

1. `lean_file_outline` on the target file: the skeleton, fast.
2. `lean_diagnostic_messages` after every edit: errors, `sorry` markers, `Try this:` suggestions. On big files pass
   `timeout_s`; `partial: true` means still elaborating, poll again.
3. `lean_goal` at a line (omit `column` for the goals before/after the line) to see the proof state; `lean_term_goal` for
   the expected type of a term.
4. `lean_hover_info` at the START column of an identifier: its type and docstring. Use it on every lemma you call.
5. `lean_local_search` BEFORE trying any lemma name (an empty result counts only when `index: consulted`).
   `lean_leansearch` (natural language → Mathlib, 90/30s), `lean_loogle` (type pattern, 3/30s), `lean_leanfinder`
   (concept, 10/30s), `lean_hammer_premise` (premises for a goal, 6/30s). After finding a name: `lean_local_search`,
   then `lean_hover_info`.
6. `lean_multi_attempt` at a proof position with a list of tactics (`["simp", "ring", "omega", "positivity",
   "exact?"]`) to test without editing; `lean_code_actions` for `exact?`/`simp?` suggestions.
7. `lean_declaration_file` to read a declaration with context (full file only when needed).
8. `lean_verify` with the fully qualified name to print axioms (standard = `propext, Classical.choice, Quot.sound`).
9. `lean_run_code` for a standalone snippet (include imports).
Compile from the shell as well: `cd /Users/tomblackburn/Developer/new-physics/openai-math/lean && lake env lean <file>`.
Imports are built; if an import is missing an `.olean`, run `lake build <Module.Name>` for that module only.
For the clean project `new-physics/brandt_bridge/` the LSP server points at the wrong root: pass `project_root` to
`lean_local_search`, and compile with `cd brandt_bridge && lake env lean <file>`.

## Rules

- **Never change a statement.** Theorem statements, structure fields and definitions in the work package are fixed. If
  a statement is false or unprovable as written, do not fix it silently: leave the proof as `sorry`, add a docstring
  `/-- UNPROVABLE AS STATED: <reason, counterexample> -/`, and report it. The parent session changes statements.
- Add helper lemmas freely, before the theorem that uses them, in the same file.
- Keep the file compiling at every stage. Work incrementally: easiest item first.
- No `native_decide`, no `axiom`, no `admit`, no `sorry` hidden in a helper without a docstring naming what is missing.
- Standard axioms only; print them at the end with `#print axioms` lines kept in the file.
- One agent per file. Do not edit any other file. Do not commit. Do not `git` anything but `status`/`diff`.
- Report at the end: each item proved or left sorry (with the exact remaining statement and why), the printed axioms,
  the compile command's output, and any Bridge lemma you found that should be reused elsewhere.
- Models: these tasks run on `sonnet`; escalate nothing yourself, report instead.
