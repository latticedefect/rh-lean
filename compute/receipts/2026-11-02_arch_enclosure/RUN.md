# arch_enclosure — 2026-11-02

## Proposal
- QUESTION: unit 28 (Tom, 2026-11-02: "I think we should move to importing and sealing"; the intake request "yes deploy the archkernel enclosure"): does the closed-form enclosure `[lowerK, upperK]` of `k(τ) − k(45)` on `[0,45]` (`N = 1000`) hold against a high-precision reference, with width `≤ 2.5×10⁻¹³`, are the eight `ρ_m` polynomial comparisons closed by non-negative shifted coefficients, what are its exact values at the nodes `τ = 0 … 45` (the 12-decimal table of `Exact.table_check`), and how many Taylor pieces would a polynomial minorant need?
- HYPOTHESIS: none registered. The runs were made during intake on 2026-11-02 (intake commit 63c5216e, arch_enclosure/, 13:59 EST) before this receipt was filed; see proposal.md.
- NODES: RH_ArchEnclosure_archKernel_enclosure, RH_ArchEnclosure_tail_enclosure, RH_ArchEnclosure_Band_ell_enclosure, RH_ArchEnclosure_Exact_table_check, RH_ArchEnclosure_step_enclosure

## Run
- commands (from this folder's `scripts/`, outputs in `data/`; every one `/usr/bin/python3 -I`, the sibling import `tail_check` for `node_table.py` and `gen_table.py` supplied by `sys.path.insert(0, '.')` through `runpy`):
  `tail_check.py > ../data/tail_check.out`; `rho_poly.py > ../data/rho_poly.out`;
  `node_table.py 0 1 … 45 > ../data/node_table.out`; `gen_table.py > ../data/step_table.lean.txt`; `piece_budget.py > ../data/piece_budget.out`.
- python: `/usr/bin/python3` 3.9.6 (macOS system python), standard library only (math, cmath, fractions). The tail and node values are exact `Fraction`s; only the reference `k` (Stirling after recurrence, error `< 1e-20`, double arithmetic) is floating point.
- machine: Darwin 25.5.0, arm64.
- repo commit at the re-run: 33a9031b50d706edaa6231cf7131eff95dad4a0d (main) + the unit-28 branch node/unit28-band-enclosure (uncommitted at the time of the run).
- original runs: during intake, 2026-11-02 ~13:59 EST; outputs in `data/intake_outputs/`. The re-run is byte-identical to them for `tail_check`, `rho_poly`, `piece_budget`, `gen_table` and identical modulo the per-line elapsed-time field for `node_table` (the intake file lists all 46 nodes, as here).
- wall time of the re-run: `tail_check` a few seconds, `node_table` 46 nodes × ~0.1 s, `piece_budget` under a minute.
- scripts, sha256 (copied verbatim from `intake/raw/plans_2026-11-02/arch_enclosure/`): `tail_check.py` 726399e9a8ca4ad6dff3c4f9d063589c315098f578a65d4c337be18b93051d86, `rho_poly.py` 64cd6ae708dc3dda1d799c2107f80baa6a2a79ab8c4f6d6fd84e56ca15da4e26, `node_table.py` ef1fed676e453d495c6e7250ee501d197aeb413a1bcd0799067d67e9bb3e0464, `gen_table.py` f63b264f31bcfbca29d5727a468543c43a19798ffbdef98e5ed6abea6b28ec4c, `piece_budget.py` 560469880fef2639fcd52b8604aa9ed9235c63d7b5828da4f46dac3644f0c52e.

## Files
- `proposal.md` (written after the run; says so), `RESULTS.md`, `scripts/`, `data/{tail_check,rho_poly,node_table,piece_budget}.out`, `data/step_table.lean.txt` (the `loTab` / `hiTab` literals as pasted in `ArchEnclosure.lean`, Part 9), `data/intake_outputs/`.
- The table is not a `Certificates/` file: it is data inside the vendored module `Vendor/Nov02/ArchEnclosure.lean` (frozen definitions `Def_RH_ArchEnclosure_Exact.loTab`, `.hiTab`), checked by `Exact.table_check` (`decide +kernel`), never `native_decide`.
