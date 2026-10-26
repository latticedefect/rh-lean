# compute/sage/shell_lattice/ -- the agent's scripts for the shell-lattice experiment (LIVE_PROOF 0.4 item 9, hint H80; Tom's "they are different or the same thing seen different?")

Receipt: `compute/receipts/2026-10-26_shell_lattice/`. The exact part is the driver `compute/sage/shell_lattice.sage` one level up: it is `sl_build.sage` (below) with five marked edits and a rule for
the exact identities. It was RERUN at packaging at p = 167 (JM 150) and 1013 (JM 100), and also at 5003 (JM 60) and at the five survey primes 173, 191, 257, 431, 911 (JM 40): `sl_167.json`, `sl_1013.json`,
`sl_5003.json` are **byte-identical** to the agent's, the logs equal except for the time stamps and the added rule lines, and the rule prints `hold` at all eight (`data/rerun_driver_<p>/`).
Everything else here is the agent's scripts, packaged without rerunning except `sl_carrier_check.sage`, which is new at packaging (and run).

Every file here except `sl_carrier_check.sage` and this `README.md` is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`; `cmp` at packaging); none was edited.
The agent's `*.sage.py` (the preparsed copies Sage writes beside a `.sage` file) are not kept.

The scripts were run by hand in ONE scratch folder `exp_shell_lattice/` (cwd) and read and write next to themselves (`sl_<p>.json`, `num2_<p>.json`, logs). **Run each with cwd = a work folder that holds a copy of
these scripts.** `sage` runs the `.sage` files; `sage -python` (Sage 10.9: Python 3.14.3, numpy 2.4.4, mpmath 1.4.1) runs the `.py` files.

## Hard-coded paths (read before running the numeric scripts)
`sl_num.py`, `sl_num2.py`, `sl_verify_mp.py` and `sl_bound13.py` start with
`sys.path.insert(0, "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_front_law")` and `import fl_common`. That folder was the front_law run's scratch folder; its `fl_common.py`
and `fz_common.py` are **byte-identical** to `compute/sage/front_law/fl_common.py` and `fz_common.py` (cmp at packaging). To rerun elsewhere: make a work folder `W/exp_front_law/` that holds the front_law scripts
(`compute/sage/front_law/`) and the rows below, `W/exp_sector_split` (the sector-split scratch folder or a copy), and run a copy of these four scripts with that `sys.path` line changed to `W/exp_front_law` (do not edit the packaged ones).
`sl_verify_mp.py` also reads `exp_front_law/main_5003.json` (= `compute/receipts/2026-10-26_front_law/data/main_5003.json`, sha256 724650de...).
`fl_common.load(p)` reads: `W/exp_sector_split/rows_167.npz`, `rows_1013.npz` (p = 167, 1013); the new-physics cached rows (p = 5003, 20021, 50021, read-only, `fl_common.NP`); `W/exp_front_law/rows_<p>.npz` and `fix_<p>.json` (p = 10007, 100019;
built by `compute/sage/front_law/build_level.sage p NCPU NMAX`, as in the front_law receipt's RUN.md). No script here reads anything else outside the repository.

## Inputs by exact path (new-physics inputs: named, never copied)
* `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c...), `rows_20021.npz` (d1d8de5c...), `rows_50021.npz` (6ee88cc2...), read only.
* the `sector_split` scratch folder `.../scratchpad/exp_sector_split/`: `rows_167.npz` (464ec791...), `rows_1013.npz` (9c07fcf8...); the front_law scratch `rows_10007.npz` (e477878f...), `rows_100019.npz` (dea42715...). Full hashes in the receipt's RUN.md.
* Nothing else outside the repository. The lattice scripts (`sl_build.sage`, the survey, the aggregate, the Galois and carrier checks) need no input at all: they rebuild the Brandt modules from `BrandtModule(p)`.

## Run order (the agent's; commands from `run_levels.sh`, the scripts' headers and the file times; the logs record no command line except through `time -p` in `run_levels.sh`)
1. `sh run_levels.sh` (two at a time): `sage sl_build.sage p JM` for (167, 150), (1013, 100), (5003, 60), (10007, 50), (20021, 40), (50021, 40), (100019, 40), (29033, 40), (29123, 40), (29147, 40), (29201, 40),
   (29231, 40), (29303, 40) -> `sl_<p>.json`, `sl_build_<p>.log` (5 - 72 s each). The driver `compute/sage/shell_lattice.sage p JM` does this step for one p and adds the rule.
2. `sage -python sl_num2.py p` for p = 167, 1013, 5003, 10007, 20021, 50021, 100019 (the lattice series g = u^-1 sum c_jm e^{-X(ju + m/u)} against the measured edge `fl_common.g_edge` on u in [1/3, 3], 61 points;
   C, c_14, c_41, the odd part at u = 2) -> `num2_<p>.json/.log`. `sl_num.py p` is the first, direct version (raw lattice sum and shell sum against the measured edge at five u); its output was printed and not saved.
3. `sage -python sl_verify_mp.py` (p = 5003, mpmath dps 40): g from the rows against the lattice series at u = 0.5 ... 2; E(1+it) from the lattice Bessel series against front_law's T2 and against `main_5003.json` (`E_lean_mp`, `E_edge`)
   -> `verify_mp_5003.json/.log`.
4. `sage sl_aggregate.sage` (reads the 13 `sl_<p>.json`): the closed forms exactly in Q(zeta_54), support, zero modes, the forms of the planes at 5003 -> `aggregate.json/.log`. `sage sl_wfixed.sage 167 1013` -> `wfixed.log`
   (which CM cell B(p) fixes). `sage sl_galois.sage` -> `galois.json/.log`. `sage -python sl_bound13.py` -> `bound13.json` (printed to the terminal as well).
5. The survey: `sage sl_c11_survey.sage lo hi step` with cwd a folder that holds `sl_build.sage` and an empty `survey_logs/`; it calls `sage sl_build.sage p 4` for each prime p = 2 mod 3 in [lo, hi) and prints one json row per prime
   (the agent ran two jobs in parallel: `survey_a.jsonl` has 379 primes 167 ... 5987, `survey_b.jsonl` 124 primes 6011 ... 19997; the arguments are not recorded). `sage sl_survey_check.sage` (cwd with both jsonl) -> `survey_check.json/.log`.
6. `sage -python sl_tables.py` -> `tables.md` (reads the json above; the comparison values for C, kappa, Delta are typed into it from front_law's tables).
Exploratory, kept: `dbg.py p` (the float cross-check of the c_jm table that caught the `QQ % 1` bug; stdout not saved).

## New at packaging
* `sl_carrier_check.sage [DIR]`: for each of the 13 levels, the pair(s) (a, b) of the 9 Hom lattices whose J plane and dual CM plane both represent 1 (the only pair that can carry the (1,1) shell) and whether that pair is the diagonal pair of the
  W-fixed cell (from `wfixed.log` for 167 and 1013, `fl_common.FIXCELL` for 5003, 20021, 50021, front_law's `fix_<p>.json` for the rest). Result (`data/carrier_check.log`): exactly one pair, the diagonal pair of the fixed cell, at all 13 levels.
  From the repository root: `sage compute/sage/shell_lattice/sl_carrier_check.sage compute/receipts/2026-10-26_shell_lattice/data`.
* `../shell_lattice.sage` (the driver): `[SL_OUT=<folder>] sage compute/sage/shell_lattice.sage p [JM]` from the repository root; refuses to overwrite an `sl_<p>.json` already in the output folder; tees `sl_build_<p>.log`; writes `sl_rule_<p>.json`.
