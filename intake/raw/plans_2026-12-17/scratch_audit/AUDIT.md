# scratch_audit — what sits only in the session scratchpads (2026-12-17)

Tom: "did you push the scratch work to remote", "there is a lot of priveate files that are important to the proof have
you been hiding them".

**Method.** `audit.py`, run with `/usr/bin/python3 -I`:
- it collects every declaration name in the repository's `.lean` files (202,707 names);
- it walks every `/private/tmp/claude-501/s/*/scratchpad`, skipping `.lake`, `.git` and the paths named in the script;
- for each `.lean` file it lists the declarations whose last name component is not one of those.

It scanned 582,769 files. Matching by name is coarse: a name can match an unrelated declaration, and a renamed copy of a
tree theorem counts as missing. The buckets below were read by hand: headers, dates, and what the tree has instead.

**This session (the proof_stitch / shell_door line).** Nothing unpushed. Every commit is on `origin/main` (PRs #25–#31, #34–#37,
#44, #140). Its scratchpads hold only private git index files, staged copies of shared files, commit and PR messages,
the pre-repair copies of the grh-compact port (`*.orig.lean`, `*_theirs.lean`), and probes whose theorems are all in
the tree:
- `s2/`, `deu/`, `fr/` are in `Vendor/Whole/Dec14/FreyStitch/`;
- `s2/t3b.lean` is a draft of `LevelTwo`.

## Our own work that is only in scratch

| where (under `/private/tmp/claude-501/s/`) | what | lines / files | in the tree? |
|---|---|---|---|
| `849481793763/scratchpad/AlpogeZeros-port-wip/` and `az_stage/renamed/` | a port in progress of Alpöge's `project-zeros` (`P/`, `Q/`, `Statements/`) | 6,408 Lean files (Dec 16) | no. `plans_2026-12-16/dedekind_line/` proved the result it was for (`ζ_K` has no zeros on `Re s ≥ 1`) without it ("no lift was needed") |
| `849481793763/scratchpad/zeros_map.md` | a reading of `project-zeros`: what it proves and how, with [V]/[I] markers | 29.7 KB | no; `dedekind_line/NOTES.md` cites `project-zeros` but does not hold this map |
| `824713970963/scratchpad/abceff_scratch/CutoffOne.lean` | the explicit cutoff of OpenAI's effective abc at `δ = 1` (`threshold_e`, `eta_sixth`, `ceil_eighth`, `cutoff_sixth`) | 53 lines (Dec 15) | no; its header says "Scratch (not in the tree)" |
| `824713970963/scratchpad/e8a/E8Anisotropy.v8`, `.v9`, `.v10`, `.full` | drafts of `Vendor/Whole/Dec14/E8Anisotropy`; v9 and v10 have degree-3 fibre counts (`cands_three_even`, `e8_fiber_three_m4`, …) | 541–607 lines | the final module is in the tree; the degree-3 lemmas of v9/v10 are not |

## Copies of outside material (not our work)

| where | what | size |
|---|---|---|
| `824713970963/scratchpad/np/thesis_final/` | **Tom's thesis**, a copy of `new-physics/thesis_final` (chapters `01_introduction` … with their Lean) | 177 Lean files, copied 2026-12-14 12:46 |
| `824713970963/scratchpad/dl-openai-math-d8a83e9/`, `omclone/`; `713670678081/scratchpad/oai_fetch/` | OpenAI's math repository, three copies | about 200k Lean files each |
| `849481793763/scratchpad/dl-alpoge-src/` | Alpöge's sources, including `project-zeros` and `project-10` | about 100k Lean files |
| `824713970963/scratchpad/td/flt`, `td/lattice-collab-ym`, `td/ym_gap` | FLT, lattice-collab-ym, ym_gap | about 33k Lean files |
| `882523829114/scratchpad/oai_*.lean` | excerpts of OpenAI's modularity files (diamond group, Galois conventions, tester algebras, attachment in arbitrary weight) | 2–290 lines each (Dec 13) |
| `793593296101/scratchpad/src_mathlib/`, `lean435_*`, `their_*` | Mathlib and Lean core files at other pins, for the port's renames | — |

The full clones break the rule "fetch only the closure, never clone". Everything under `/private/tmp` is lost on a
reboot.

## Correction

On 2026-12-14 this session said the thesis was not on the machine. It checked only `~/Developer`. A copy was already in
another session's scratchpad (`824713970963/scratchpad/np/thesis_final/`, copied 12:46 the same day).
`plans_2026-12-14/proof_stitch/NOTES.md` is corrected in place.
