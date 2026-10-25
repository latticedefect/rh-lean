# CLAUDE.md — rh-lean

One job: a kernel-checked Lean 4 proof of Mathlib's `RiemannHypothesis`, grown as a DAG of frozen statements and
generated solutions. Read `docs/ARCHITECTURE.md` (layout, flow, gates), `docs/TRUST.md` (what is checked) and
`docs/SWARM.md` (roles) before anything else. `SKILL.md` and `references/` are the Prove2me platform's own docs.

## The one rule
Do only what Tom asked, in the smallest form that is still that thing, then stop and report. When a step fails or
needs something that does not exist (a tool, a lemma, a scope), stop, say so in one line with the options, and wait.
Never fix forward. Never install, uninstall or configure anything on the machine. Never write outside this repository.
Never pull in a file, script or patch that has not been read end to end.

## Environment
Lean `v4.33.1` / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (Prove2me's default). `lean-toolchain`,
`lakefile.lean`, `lake-manifest.json` are committed and frozen; a change is a `bump/` branch with Tom's yes.
Build: `lake build` (Solutions, the default target); `lake build FinalCheck` is the axiom gate (fails until the root closes).
Work on this repository only from a Claude Code session opened in this folder, so `.claude/settings.json` hooks bind.

## Layout (see docs/ARCHITECTURE.md for the full table)
`Theorems/Thm_<id>.lean` one frozen statement each (open ⇒ `by sorry`; proved ⇒ `p2m_exact_reverting @P2MW.S_<id>.solution`) ·
`Solutions/S_<id>.lean` one generated `theorem solution` in `namespace P2MW.S_<id>` · `Definitions/Def_<name>.lean` ·
`Certificates/` (`decide`/`rfl` only) · `Refutations/` · `ForMathlib/` · `P2M/Util.lean` (FLT tactics, verbatim) ·
`intake/` (material to read and rebuild; not built) · `dag/nodes.yaml` (registry, no status) · `dag/transfer.yaml`
(ledger) · `compute/` (Sage generators, receipts, `INDEX.md`) · `blueprint/` · `LIVE_PROOF.md` (the map; §8 negatives) ·
`literature/` · `paper/` · `docs/` · `scripts/` · `.github/`.

## The loop
- Experiments: `exp/<name>` branch; the Sage script's proposal block is filled before the run; the run writes its receipt
  folder; verdict negative ⇒ `LIVE_PROOF.md` §8 the same day; `scripts/receipts-index.py` regenerates `compute/INDEX.md`.
- Statements: `replan/<topic>` branch, statements only: `Thm_` stub + `dag/nodes.yaml` entry + `@[blueprint]` +
  `scripts/lock-update.sh`; a blind read-back by an auditor that sees only the Lean; Tom confirms and merges (Gate A).
- Solutions: `node/<id>` branch, one solution, generated from its source by the pipeline (`scripts/extract_decl_graph.lean`,
  `scripts/extract_sketch_info.lean`, skeleton subtraction) with a `-- GENERATED from <source>@<commit>` header; the
  statement's closing line; `lake build`, `sh scripts/forbidden-scan.sh`, `sh scripts/lock-check.sh`; PR; Tom merges
  (Gate B); tag `sealed/<id>`. Never typed by hand.
- Ledger: every `Solutions/` and `Definitions/` file has a row in `dag/transfer.yaml`, written in the same commit.
- Main: never a solution with `sorry`, never an unconfirmed statement, never an unreceipted number, never a stored status.

## Checks you run before saying "done"
`sh scripts/forbidden-scan.sh` · `sh scripts/lock-check.sh` · `/usr/bin/python3 scripts/receipts-index.py` ·
`sh scripts/mk_roots.sh` (roots current) · `lake build` · `lake build FinalCheck` (report its axiom line as printed) ·
`sh scripts/blueprint.sh` when statements changed. CI (`.github/workflows/ci.yml`) is manual-only for now.

## Never
`sorry` in a Solution; `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial def`, `#eval`,
`debug.skipKernelTC` anywhere; raising `maxHeartbeats` in a Solution; editing a committed `Theorems/` or `Definitions/`
file beyond the closing line; a Solution importing its own statement; `import Mathlib` in a Solution (targeted imports);
commits or pushes to `main`; force pushes; more than one node per branch; a status written by hand; Fable agents
(every agent call names Opus or Sonnet); uploading to Prove2me without Tom's yes.
