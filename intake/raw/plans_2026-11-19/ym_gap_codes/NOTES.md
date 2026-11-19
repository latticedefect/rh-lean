# ym_gap_codes: the code drawings of ym_gap, copied for the codes page (2026-11-19)

Tom, 2026-11-19, on the sister project's code page: "take their golay hamming codes and stuff they have its very good".

The page is `dag/viewer/codes.html`, written by `scripts/codesview.py`. It ports three sections of ym_gap's
`scripts/codeview.py` (which writes ym_gap's `dag/viewer/code.html`): its §3 (the Hamming code of Moxness's appendix B and
the thesis's `[7, 4, 3]` on its Fano plane, a decoder, the cosets, the 168 relabellings, the supports of `ProjectedAreas`),
its §4 (the thirty Fano planes of eq. (16) and the 480 octonions) and its §10 (the Golay code `[24, 12, 8]` from the
squares mod 11 and from the squares mod 23). The generator reads only the files of this folder, never ym_gap itself, and
stops if a file's sha256 differs from the table below.

## Where the files come from

ym_gap is the sister project beside this repository (`../new-physics/ym_gap`). ym_gap commit
`a010cb5d64f422fc6372deb405dadea1135b2349` (its `HEAD` when the files were copied). Each file below is tracked there and is
clean at that commit (`git status --porcelain <file>` printed nothing). Each was read end to end and copied unchanged
(`cp -p`; the sha256 of the copy equals the sha256 of the source).

| file here | ym_gap path | last ym_gap commit touching it | sha256 |
|---|---|---|---|
| `YMGap/E8Names.lean` | `YMGap/E8Names.lean` | `93401bc81` | `229ccb11dd0289a3f8271b6496438fa2b5d56627bf2ece4f2e3529bd26cbc2a5` |
| `YMGap/ProjectedAreas.lean` | `YMGap/ProjectedAreas.lean` | `af7d56a86` | `d128e2fccfec6f8bbef50915b599e268c89b3a04c0f555bcd77592fb368f3b10` |
| `YMGap/GolayCode.lean` | `YMGap/GolayCode.lean` | `52c31fe32` | `ffab9cc910a41b224e78180c43f464e9e72e8839fd65721489868623df3b3828` |
| `YMGap/GolayQR.lean` | `YMGap/GolayQR.lean` | `4c816868a` | `e846e5a30b4fbd8d38a80a9454e1179c9116eb55efcbcccee0fd4498398f0550` |
| `YMGap/GolayOctads.lean` | `YMGap/GolayOctads.lean` | `77ff85526` | `b0a4b2feabeb57b3f29b6f754ca6f8996399eb68b2a27f1ca69ed3a535ff384c` |
| `scratch_golay/weights.out` | `scratch_golay/weights.out` | `cb46a6f0a` | `f1ecedc82b8caa9713d6376de9f310ef7fc2c47a183c282e4a0e6462d81713b5` |
| `scratch_golay/axioms.out` | `scratch_golay/axioms.out` | `cb46a6f0a` | `ca0fe359d6cdd573f6f6d1c904ecc934745d1b2a15da48b4d43ed14aa6918a01` |
| `scratch_golay/axioms_qr.out` | `scratch_golay/axioms_qr.out` | `4c816868a` | `2d5490defdaf1724620973ee8947a08ee379ee7d07ab4bba8d28284cf5596c97` |
| `scratch_golay/axioms_octads.out` | `scratch_golay/axioms_octads.out` | `77ff85526` | `d90ad74e21b914b313762ff45f411907753b9a3efc4c57c2fa4b82edfceb396c` |
| `scratch_e8_appendix/axioms.out` | `scratch_e8_appendix/axioms.out` | `cb739195d` | `152fa06502c924b3001fd2354a4ff4c1280cdb6917369fdb060029648306f11e` |

What the page reads from each:

* `E8Names.lean`: the generated `rows` of appendix B (256 rows: word, vector, root, height, names, the two octonions),
  `allNames` (to find the rows named `Hamming` and `Idempot`), `thesisFano`, `fanoTable`; the definitions `IsCode`,
  `puncture0`, `extendParity` and the statements of its theorems, as written; the part "What this settles and what it does
  not" of its docstring, as written.
* `ProjectedAreas.lean`: `supports`, the fourteen sets of four axes.
* `GolayCode.lean`: `squareSet`; the definitions `squareSet`, `biplaneIncidence`, `X`, `parity`, `encode`; statements.
* `GolayQR.lean`: `qrSet`, `sigma`, `basisK`; statements.
* `GolayOctads.lean`: the numbers in the statements of `chunk0` … `chunk15`, `count_total`, `weight8Words_card`,
  `octads_card` (and `minWeight_eq_eight` from `GolayCode.lean`), read from the statements as written; statements.
* `scratch_golay/weights.out`: the weight distribution, row weights, minimum weight and number of words that ym_gap's
  script `scratch_golay/weights.py` printed (a ym_gap script output, not an rh-lean receipt).
* `scratch_golay/axioms*.out`, `scratch_e8_appendix/axioms.out`: ym_gap's `#print axioms` output, shown as written beside
  the name it is about. A name with no line in these files is shown as having no recorded output.

Not copied, and why: `scratch_golay/weights.py` and the `axioms*.lean` inputs (the page reads only their outputs, which name
each theorem in full); `scratch_e8_appendix/gen_lean.py` (the paper's spelling of the 41 names, used by ym_gap's §1, which
is not ported); ym_gap's `README.md` (the page shows the module docstrings instead); `PlaquetteCell.lean`, `NormTwo.lean`,
`E8Block.lean`, `HalfStepPairs.lean`, which the copied files import (the page reads no data from them); `codeview.py`,
`viewlib.py` (ported, not copied: `scripts/codesview.py` is written for `scripts/receiptlib.py`).

## Status

These copies are not built in rh-lean: `intake/` is neither built nor scanned, and no lakefile target names them. No door
applies them: no Lean of rh-lean imports or uses any of their statements, so they are on no route (no route). Their Lean
names are in neither `dag/routes.jsonl` nor `dag/intake_graph.jsonl`; the page shows each with a badge saying it is a ym_gap
statement, not in rh-lean's DAG, with its axiom line copied from ym_gap's output where one exists. rh-lean's own statements
on the same codes (`RH.TwoSheets`, `RH.Connect.Octavians`, `RH.RHCurves.card_PSL2_7`) are shown beside them with their
status from `dag/routes.jsonl`. Counts and pictures made in the browser are pictures of the definitions, not receipts.
