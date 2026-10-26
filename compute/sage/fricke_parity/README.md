# compute/sage/fricke_parity/ -- the agent's scripts for the Fricke-parity experiment (hint C3 / H35)

Receipt: `compute/receipts/2026-10-26_fricke_parity/`. The exact-split check (Part 0) is the driver `compute/sage/fricke_parity.sage` one level up,
which builds the Brandt columns (the agent's `fp_build.sage` as its body) and then runs `fp_part0.py` from this folder.

Every file here except `fp_part0.py` and this `README.md` is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`; `cmp` at
packaging); none was edited. `fp_part0.py` is lines 5-127 of `fp_analyze.py` (Part 0 and (i)c) with four marked edits and a verdict tail, written at packaging.
The agent's `fp_build.sage.py` (the preparsed copy Sage writes beside a `.sage` file) is not kept.

The scripts were run by hand, one by one, in ONE scratch folder `exp_fricke_parity/` (cwd), and they read and write next to themselves; they import
each other (`fp_win`, `fp_window_mp`), so **run each with cwd = a work folder that holds a copy of these scripts**, with the Brandt level caches in a sibling
folder `../exp_hecke_generator/` (`level_<p>.npz` for p = 167, 1013, 5003: keys `u`, `CM`, `Wperm`, `B<q>`, `primes`; built by
`compute/sage/hecke_generator/build_level.sage`; not in git, the `level_<p>.json` of the same levels are in `compute/receipts/2026-10-26_hecke_generator/`).
`sage -python` is the interpreter for the Python scripts (numpy, scipy, mpmath of Sage 10.9). Nothing here reads anything from `new-physics`.

## Run order (the agent's; the commands are the ones in the first lines of its logs and in its RESULTS.md "Runtimes" block; times from the `time` lines)
1. `sage fp_build.sage 1013 90 8` (17 s), `sage fp_build.sage 5003 2162 10` (38 s), `sage fp_build.sage 20021 34410 6 25 32 1209` (15 min; no level cache at 20021, so the CM
   cells are given and W is read off M(p) on the column set) -> `fpb_<p>.npz/.json/.log`. K = N0 N. Gate printed: recomputed columns against the cached B_q, 0.0 at all three.
   (Part 0's identity is checked by the driver `compute/sage/fricke_parity.sage p K NCPU`, which does this step.)
2. `sage -python fp_window_mp.py 46 12` (29 min), `... 185 12` (32 min), `... 9 3` (39 min) -> `fpw_<N>.json/.log`: the pole-free Weil forms on the even (cos, 16) and odd (sin, 15)
   spans in mpmath at 40 digits, two quadrature levels; adapted from `intake/raw/research/sage_2026-10-24/pontryagin_index/mp_window.py` (in this repository).
3. `sage -python fp_lambda.py 1013 30 0.025 3` (20 min), `... 5003 20 0.03 6` (18 min), `... 20021 10 0.03 5` (12 min) -> `fpl_<p>.json/.log`. It reads the rows S, D from `fpa_<p>.json`, so it was run
   after a first `fp_analyze.py p` (below) at each level (file times in `log.txt`).
4. `sage -python fp_analyze.py p` for p = 1013, 5003, 20021 (4 s, 20 s, 23 s for the last run), run twice at each level: the first time before `fpw_<N>.json` existed (it then stops after (ii) and
   writes the rows), the second after (the file times show 08:21 and 09:22 at 1013, 08:34 and 08:43 at 5003, 08:44 and 09:15 at 20021) -> `fpa_<p>.json/.log` (Parts 0, (i)c, (ii) inertias, the window comparison, (iii) rank test, floor and fixed-map recipes with controls, (iv)
   trivial row; needs `fpb_<p>.npz`, and `fpw_<N>.json` for the window parts: `fpw_9` for 1013, `fpw_46` for 5003, `fpw_185` for 20021).
5. `sage -python fp_module167.py` (1 s) -> `fpm_167.json`: pencil inertia on the W = +1 / -1 eigenspaces of the 167 module (from `../exp_hecke_generator/level_167.npz`), photon's W-parity.
6. `sage -python fp_tables.py 1013 5003 20021 > tables.md`; `fp_show.py p` prints the recipe table of one `fpa_<p>.json` (a convenience; its output was not saved).

`fp_win.py` is the float64 window toolkit (basis, A_kl(t) by FFT correlation and spline, recipe weight vectors), imported by `fp_build.sage` and `fp_analyze.py`; `fp_window_mp.py` is imported by
`fp_analyze.py` for its pure function `lambdas` only (the gate of the float comb against the mpmath comb).

## Inputs read from outside this repository
None from `new-physics`. The only external inputs are the level caches `level_<p>.npz` (above, the hecke_generator run's scratch folder, regenerable) and, at 20021, none (the build computes
`BrandtModule(20021)` itself, about 16 s to build and 15 min for the columns).
