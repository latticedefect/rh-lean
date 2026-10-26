# compute/sage/diagonal_shells/ -- the agent's scripts for the diagonal-shells experiment (LIVE_PROOF 0.4 items 8, 9; hints H79, H81, H83; Tom's "is 5 at where they swap?" and "run it")

Receipt: `compute/receipts/2026-10-26_diagonal_shells/`. The exact part is the driver `compute/sage/diagonal_shells.sage` one level up: it is `sl_build.sage` (below, byte-identical to `compute/sage/shell_lattice/sl_build.sage`) at JM = 100 with five
marked edits (the same as `shell_lattice.sage`'s) and a rule (12 items) for the exact identities this experiment found. It was RERUN at packaging at p = 167, 1013, 5003 (as asked) and also at the other 16 levels: `sl_<p>.json` is **byte-identical** to the
agent's at all 19, the logs equal except for the time stamps and the added rule lines, and the rule prints `hold` at all 19 (`data/rerun_driver_<p>/`). Every other script here was RERUN at packaging from the regenerated `sl_<p>.json` in a work folder
and every json, log and `tables.md` it wrote is **byte-identical** to the agent's (`data/rerun_packaging.txt`).

Every file here except `README.md` is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`; `cmp` at packaging); none was edited. The agent's `*.sage.py` (the preparsed copies Sage writes beside a `.sage` file) are not kept.
The scripts were run by hand in ONE scratch folder `exp_diagonal_shells/` (cwd) and read and write next to themselves (`sl_<p>.json`, `phaseA.json`, logs). **Run each with cwd = a work folder that holds a copy of these scripts.**
`sage` runs the `.sage` files; `sage -python` (Sage 10.9: Python 3.14.3, numpy 2.4.4, mpmath 1.4.1) runs `ds_p5.py`. Whole chain at packaging: about 4 - 10 s per script, 4 - 9 s per level for the build.

## Hard-coded paths (read before running `ds_p5.py`)
`ds_p5.py` starts with `sys.path.insert(0, ".../scratchpad/exp_front_law")` and `import fl_common`, and sets `HERE = ".../scratchpad/exp_diagonal_shells"` (reads `sl_5003.json`, `sl_20021.json`, writes `p5.json` there). The first folder was the front_law run's
scratch folder; its `fl_common.py` is **byte-identical** to `compute/sage/front_law/fl_common.py` (cmp at packaging; `fz_common.py` is the same as that folder's). To rerun elsewhere: make a work folder `W/` holding the scripts and the 19 `sl_<p>.json`, a folder
`W_front_law/` holding `compute/sage/front_law/fl_common.py` and `fz_common.py`, and run a COPY of `ds_p5.py` with those two lines changed (do not edit the packaged one); that is what was done at packaging (`ds_p5_work.py`, two lines differ; output byte-identical).
No other script has a hard-coded path. `fl_common.load(p)` reads, for p = 5003 and 20021, the new-physics rows below (read-only).

## Inputs by exact path (new-physics inputs: named, never copied)
* `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532) and `rows_20021.npz` (sha256 d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad): `ds_p5.py` only (through `fl_common.g_edge`), the measured edge at 5003 and 20021.
* Nothing else outside the repository. The lattice scripts (`sl_build.sage`, `ds_phaseA.sage`, `ds_mech.sage`, `ds_phaseB.sage`, `ds_lib.sage`, `ds_mcols.sage`, `ds_swapratio.sage`, `ds_diagclosed.sage`, `ds_tables.sage`) need no input at all but the `sl_<p>.json` they or their predecessors write:
  they rebuild the Brandt modules from `BrandtModule(p)`.

## Run order (the agent's; from the file times, the scripts' headers and `run_levels.sh`; the logs record no command line except `time -p` in `run_levels.sh`)
1. `sh run_levels.sh` (two at a time): `sage sl_build.sage p 100` for p = 167, 1013 (together), 5003, 20021, then 1019 1049, 1061 1091, 1097 1103, 1109 1151, 1163 1181, 1187 1193, 1283 1361, 1889 -> `sl_<p>.json`, `sl_build_<p>.log` (5 - 11 s each). The driver `compute/sage/diagonal_shells.sage p [100]` does this step for one p and adds the rule.
2. `sage ds_phaseA.sage` (167, 1013, 5003 only; reads `sl_<p>.json`): the diagonal, the zero sets, S and G, c_{1,25}, the zero map at 5003 -> `phaseA.json/.log`.
3. `sage ds_mech.sage 5003` (the per-pair decomposition of c_jm into pair sums P_ab, classification of the 194 zeros) -> `mech_5003.json/.log`. The rule was FROZEN after this (`rule_frozen.md`, 13:30:06), having read 167, 1013, 5003 only.
4. `sage ds_phaseB.sage` (all 19 levels; the frozen rule, the diagonal set, the identities S, G, the mechanism Q_0 = Q_1 = Q_2 at every zero, I5 extended to j, m <= 100) -> `phaseB.json/.log`.
5. `sage ds_mcols.sage 5003 1000` (loads `ds_lib.sage`; the columns m <= 1000 for j in {1, 7, 13, 19, 25} and the row j = 27) -> `mcols_5003.json/.log`.
6. `sage -python ds_p5.py` (c_17, c_71 against the measured edge at 5003 and 20021) -> `p5.json/.log`.
7. `sage ds_swapratio.sage` (the swap ratio, post hoc) -> `swapratio.json/.log`. `sage ds_diagclosed.sage` (the closed form of the nonzero diagonal, found after the run) -> `diagclosed.json/.log`. `sage ds_tables.sage` -> `tables.md` (reads `phaseB.json`, `mcols_5003.json`, `swapratio.json`, `p5.json`).

## The two script repairs (the agent's report; the earlier logs were overwritten and are NOT kept)
* `ds_phaseA.sage`: the first run (log and json born 13:27:05 / 13:27:10) crashed in the JSON dump (Sage integers and cyclotomic elements are not JSON-serialisable); the function `sage_to_py` was added (file written 13:27:44) and the script rerun (13:27:49). Nothing else changed. The packaged file is the repaired one.
* `ds_phaseB.sage`: the first run (log born 13:30:41, after `rule_frozen.md`) tested the mechanism with "Q_0 = Q_1 = Q_2 and Q_0 != 0", which is too strong (22 zeros, the row j = 27 with 9 not dividing m, have Q_0 = 0); the test was split into "Q_0 = Q_1 = Q_2 at every zero" plus the list `zeros_where_photon_row_also_0` (file written 13:31:11) and rerun (13:31:24). The packaged file is the repaired one. The first run's output (it did not reach the json dump) is not kept.

## New at packaging
* `../diagonal_shells.sage` (the driver): `[DS_OUT=<folder>] sage compute/sage/diagonal_shells.sage p [JM]` from the repository root (JM default 100); refuses to overwrite an `sl_<p>.json` already in the output folder; tees `sl_build_<p>.log`; writes `ds_rule_<p>.json`.
