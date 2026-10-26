# compute/sage/sector_split/ -- the agent's scripts for parts (A)-(D) of the sector-split experiment

Receipt: `compute/receipts/2026-10-26_sector_split/`. The exact-identity check (part 0) is the driver `compute/sage/sector_split.sage`
one level up, not a file in this folder. Every file here is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`);
none was edited. They were run by hand, script by script, in ONE scratch folder `exp_sector_split/` (cwd), and they read and write next to
themselves: **run each with cwd = a work folder that holds a copy of these scripts**, and put the level caches in a sibling folder
`../exp_hecke_generator/` (`level_<p>.npz`, built by `compute/sage/hecke_generator/build_level.sage`; `level_<p>.json` are in the
hecke_generator receipt). Nothing writes `__pycache__` (they set `sys.dont_write_bytecode` or are run with `PYTHONDONTWRITEBYTECODE=1`).
`sage -python` is the interpreter for the Python scripts (numpy, scipy, mpmath of Sage 10.9).

## Run order (the agent's order; times from its logs, shared machine at load about 50)
1. `sage compute/sage/sector_split.sage 167 NCPU 16000 61` and `... 1013 NCPU 16000 31` (repository root; part 0, the exact identity; 1 min each);
   copy its `rows_167.npz`, `rows_1013.npz` into the work folder (they are the input of every later script at 167 and 1013).
2. `sage ss_leta.sage` (6 s) -> `leta.npz`, `leta.log`: L(eta, s) = zeta_{Q(2^(1/3))}/zeta by PARI, on Re s = 1, t in [0, 40.6] step 0.001, and its zeros.
3. `sage ss_control.sage 1013 NCPU 4000 6` and `sage ss_control.sage 5003 NCPU 8000 3` (< 10 s each plus Sage start-up; NMAX and NSEED are read off the logs'
   "theta pairs ... to n = 4000 / 8000" and the seed lines; NCPU is not recorded) -> `ctrl_<p>.npz/.json/.log` (random photon-free vectors; rng seed 20261026 + p).
4. `sage -python ss_signal.py p` for p = 167, 1013, 5003, 20021, 50021 (<= 5 s each) -> `signal_<p>.json/.log` (part C).
5. `sage -python ss_zeros.py p [objects]` for p = 167, 1013, 5003, 20021, 50021 (200 s, about 420 s, 275 s, 509 s, 689 s) -> `zeros_<p>.json/.log`
   (parts A and B; most of the time is the mpmath functional-equation checks; `zeros_<p>.log` is opened in append mode and 167 and 1013 were run in several invocations (objects given as the second argument), so their logs repeat the first line; the arguments are not recorded).
6. `sage -python ss_ctrl_zeros.py p` for p = 5003, 1013 (135 s, 215 s) -> `ctrlz_<p>.json/.log` (part D).
7. `sage -python ss_eigen.py p` for p = 167, 1013, 5003 (< 10 s each) -> `eigen_<p>.json/.log` (float64 eigenbasis check of the identity).
8. `sage -python ss_front.py` (needs `zeros_*.json`, `leta.npz`) -> `front.json/.log` (sector fronts with spline-refined predicted zeros); `sage -python ss_sigzero.py` -> `sigzero.log`.
9. `sage -python ss_qrcheck.py` (about 4 min) -> `qrcheck.log`: float64 rotated-split quadrature against the mpmath split at 6 points per sector, p = 1013, 5003, 20021 (<= 2.5e-13).
10. `sage -python ss_tables.py > tables.md` (needs all the json and npz above).

`fz_common.py` is the shared quadrature code of `forward_zeros` (new-physics, 2026-10-24) as the agent copied it into its scratch folder
("copied here after reading, so no `__pycache__` is written into the repo", proposal.md); it is imported by `ss_zeros.py`, `ss_ctrl_zeros.py`, `ss_qrcheck.py`.
Its `load()` (which would read `../brandt_rows/rows_<p>.npz`) is not called by any script of this experiment.

## Inputs read from outside this repository (new-physics; NOT copied)
The repository copy of `brandt_rows/` has no `.npz`, so the agent read, read-only, the rows of the three large levels (the paths are written in the scripts):

    /Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz
    /Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_20021.npz
    /Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_50021.npz

read by `ss_zeros.py`, `ss_signal.py` (5003, 20021, 50021), `ss_eigen.py` (5003 only) and `ss_qrcheck.py` (5003, 20021). Keys used: `G[1][1]` (the eta row S, real part),
`D_f<c>_r1` with the Frobenius-fixed cell c = 0, 2, 2 at 5003, 20021, 50021 (the dual D), `aeta`, `window`, `NMAX`. The scripts' own `FIXCELL = {5003: 0, 20021: 2, 50021: 2}`.
Also read: `../exp_hecke_generator/level_<p>.npz` (`ss_eigen.py`, `ss_control.sage`: keys `u`, `CM`, `Wperm`, `B<q>`, `primes`) and `level_<p>.json` (part 0), p = 167, 1013, 5003.
At 20021 and 50021 W is not cached: the dual D is the A-independence choice of `rows_afe.sage` (new-physics), confirmed here only through the sectors' functional-equation signs.
