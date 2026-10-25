# CLAUDE.md — openai-math (Tom's fork of OpenAI's proof)

**When Tom gives a direction, build it in Lean first.** Whatever fails becomes a named Lean input (a sorry'd theorem
with a docstring, or a hypothesis); report the Lean result. Do not first check walls or prior LPs, re-derive known
obstructions, or stop with "can't" or a question. Analysis only when he asks a question. "build" = stop analysing.

**Read `LIVE_PROOF.md` (this folder) first, every session and after every compaction.** It maps the live proof from Lean
traces: OpenAI's final theorem and its chain, the sockets where our work bolts on, every Bridge theorem concluding RH or
ζ ≠ 0 with its open input, and what is not constructed. If it and the Lean disagree, re-run its trace scripts.

- **Work only in this tree:** branch `thesis-bridge`; OpenAI's Lean under `lean/OAI/NumberTheory/DirichletL/` (edited in place
  at `08ed419de`, boundary 41999/48000) plus our additions in `lean/OAI/Bridge/`.
- **Not the work:** `thesis_final/` (prose and old Lean, stale), `../openai-math-theta48000/` (stale copy),
  `lean/OAI/Thesis/` and `lean/OAI/Bridge/PaymentPhoton.lean` (reference only).
- Then `git log --since=<two days ago> --reverse` on `thesis-bridge` for anything newer than LIVE_PROOF.md.
- New results bolt onto a named socket in LIVE_PROOF.md §2. Build all Bridge modules together and `#print axioms`.
- Commit at the end of every working step on `thesis-bridge` (Tom, 2026-10-24: work left uncommitted or outside the tree
  is invisible to him and to the next session). Never push to `origin` (openai/math). No git worktrees. Never delete a
  copy or branch without Tom's word.
- Everything written goes into this checkout: Sage results and notes under `research/`, never only in the app's
  side-session-notes or a scratchpad. `new-physics` is a sparse checkout: `git add --sparse`.
- Before any Bridge step, read the relevant thesis folder in full (LIVE_PROOF §7.7 lists the unread corpus) and add
  what it holds to LIVE_PROOF §7.2.
- Read and search Lean with the lean-lsp MCP tools (`lean_references`, `lean_declaration_file`, `lean_file_outline`,
  `lean_hover_info`, `lean_local_search`), not grep/sed. Every agent prompt that touches Lean says to use them.
- Search `lean/OAI/Bridge` before calling anything open. Do not add new "RH from X" spines that restate the open input;
  each step removes a hypothesis or sorry from an existing chain. Report progress as the Lean-traced list of remaining
  hypotheses/sorries, not "builds, standard axioms": run `lean/scripts/wiring_report.sh` after building (writes
  `lean/scripts/wiring_report.txt`: every RH / ζ ≠ 0 / β ≤ θ theorem with its sorry leaves, `[OPEN P]` predicate
  inputs and `[STRUCT S]` structure inputs).
