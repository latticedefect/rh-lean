# Brief for the scratchpad reviewers (2026-12-17)

Tom: "clean you mess up review each thing and see if it needs to be int". The repository is
`/Users/tomblackburn/Developer/rh-lean`: a Lean 4 proof record. Read its `CLAUDE.md` and `dag/STATE.md` §1 first. Sessions
left work in their harness scratchpads under `/private/tmp/claude-501/s/<id>/scratchpad/`, which a reboot deletes and no
later session reads.

The earlier rescues covered only the repo's own scratch folders. Use their verdict style:
- `intake/raw/scratch_rescue_2026-12-14/SCRATCH_TRIAGE.tsv` (verdicts: covered, check-file, UNIQUE, thesis-derived);
- `intake/raw/scratch_rescue_2026-12-17/INVENTORY.tsv`.

## Your job (read-only)

Review every item in your scratchpad(s) and decide whether it needs to be in the repository.
- An item is a file, or a folder that is one unit of work (a staged port, a set of drafts of one module).
- Use the owning session's transcript (given below; JSONL; grep it for the item's path) to learn what the item was for
  and what the session did with it.
- Compare by content, not only by name:
  - for Lean: the declarations and their statements, against the tree (`Vendor/`, `Theorems/`, `Definitions/`,
    `Solutions/`, `Ports/`, `intake/`);
  - for notes and readings: distinctive sentences or numbers, against `intake/` and `dag/`.
  - The repo has 202k declarations; `grep -rlw --include='*.lean' NAME` (quote the glob, the shell is zsh) is the quick
    check.

## Verdicts, one per item

- `in-repo`: the same content is in the repo. Give the path.
- `superseded`: a draft of something now in the repo that drops nothing of value. Give the path. If a later version
  dropped real results (theorems, a computation, a reading), the verdict is `NEEDED` instead.
- `check`: a probe that only prints axioms or types, or checks an import.
- `staging`: git index files, staged copies of shared files (`Vendor.lean`, `STATE.md`, `backlog.tsv`, `*.jsonl`
  graphs), commit or PR messages, build logs with no result in them.
- `outside-copy`: a copy of material from outside this repo (OpenAI's math repo, Alpöge's sources, Mathlib or Lean core,
  FLT, lattice-collab-ym, Tom's `new-physics`/`thesis_final`). Say where it came from and whether the repo already uses
  it (`Ports/`, `intake/`).
- `NEEDED`: our own work, not in the repo, with real content (theorems, a reading, a computation, a tool that produced
  something in the tree). Say what it is, whether it compiles if you can tell (do not run builds), and where it belongs:
  - Lean beside the module it extends (`Vendor/Whole/<MonDD>/<Folder>/`);
  - readings and notes in the intake folder of the work they belong to (`intake/raw/plans_<date>/<folder>/`).

## Output

Write one TSV, `intake/raw/plans_2026-12-17/scratch_audit/review/<scratchpad-id>.tsv`, with the columns
`item	kind	what it is	verdict	repo path or target	basis`, one row per item. Follow it with a few lines of summary in
your reply: the NEEDED items, ranked by value to the proof.

## Do not

- Modify, move or delete anything in the scratchpads.
- Write anywhere but your TSV.
- Build or run Lean.
- Commit.
- Open `chrome-prof-*` (a browser profile).
- Read the outside clones file by file; one row per clone is enough.
