# compute/sage/link5/ -- the agent's scripts for the link-5 experiment (LIVE_PROOF 0.4 items 7, 10, 11 and the new item 12; hints H84 - H86, new H87; Tom's "are you sure it fails or not done properly" and "so can't you refine and test and make this fit")

Receipt: `compute/receipts/2026-10-27_link5/`. The cheap part is the driver `compute/sage/link5.py` one level up. **It is a `.py`, not a `.sage`: Sage supplies the Brandt module (`BrandtModule`, `charpoly`, the theta series of the CM cells) and
the rest is numpy / mpmath**, so it is run with `sage -python` (Sage 10.9: Python 3.14.3, numpy 2.4.4, mpmath 1.4.1):

    [L5_OUT=<folder>] sage -python compute/sage/link5.py        (4 - 8 min depending on the load, 295 s at the packaging run; from the repository root)

It imports `l5core.py` from this folder unchanged and checks (A) the pencil at 5003 (inertia (417, 0, 1) at l = 2, 3 by numerics and by an exact Sturm count; the photon the only negative direction), the Sylvester / Weyl content of the Lean hypothesis
(an explicit vec for every Q with at most one negative eigenvalue, the bound -lambda_2 attained and never undercut), the rows dictionary (the Brandt-direct pencil Gram of the Hecke orbit equals the integer combination of the cached rows),
(B) the theta-series extension of the rows to n = 20000 against the cache, and (C) the Weil side at the smallest span a = (log 46)/8 (Q_eta, Q_level by two contour shifts, per-eigenvalue inertia, the conductor term, the Lean hypothesis and its
minimal defect); it ends with a rule (6 items, never set by hand) that prints `CHEAP PART at p = 5003: hold` or `FAIL`. It refuses to overwrite a `link5_rule.json` already in the output folder (a rerun is a new dated folder).
Everything else is the scripts below.

Every file here except `README.md` is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`; `cmp` at packaging); none was edited. The agent's `l5_extend_rows.sage.py` (the Sage preparser's output) and `__pycache__` are not kept.
The scripts read and write in the **current directory** (`rows_ext_5003_<n>.npz`, `pencil_5003.npz`, `weil_5003[_x6].npz|json`, `forms_<p>_<MF2>_frac<f>.json`, `analysis_5003.json`, `kappa_5003.json`, `decomp_5003.json`, `strip_iv.json`, `binned_cmp.json`, `p2_*.json`, `tables.md`; logs by shell redirection):
run each with cwd = a work folder holding copies of these scripts (`sage -python` for the Python ones, `sage` for `l5_extend_rows.sage`). `dr_forms_frac.py` writes its json next to **its own file**, not in the current directory.

## Hard-coded paths (read before running)
* `l5core.py`: `INTAKE = "/Users/tomblackburn/Developer/rh-lean/intake/raw/research/sage_2026-10-24"` (the 39 / 41 / 41 strip zeros `forward_zeros/zeros_<p>.json`, the 41 zeros of L(eta) `joint_weil/lfun_zeros.json`), `BR = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/"`
  (the cached rows, read in place, never copied), `RC = "/Users/tomblackburn/Developer/rh-lean/compute/receipts/"` (the main checkout's receipts: `2026-10-25_dual_remainder/farzeros_5003_all.json` and `forms_5003_19.json`, `2026-10-26_far_left_zeros/data/zeros_*.json`).
* `l5_extend_rows.sage`: the same `BR`. `dr_forms_frac.py`: the same rows path and `INTAKE` (it is `compute/sage/dual_remainder/dr_forms.py` with two lines changed: the window `2a = FRAC * log N` through the environment variable `L5FRAC`, and the output name `forms_<p>_<MF2>_frac<L5FRAC>.json`).
* `l5_highzero_check.py`: the far_left_zeros receipt's `data/zeros_P3b_eta_50021.json` by absolute path. No other script has a hard-coded path.

## Inputs by exact path (new-physics inputs: named, never copied)
* `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532), `rows_20021.npz` (d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad), `rows_50021.npz` (6ee88cc2cacf2fc2893118e34a0b02c799c8b5ea83839d0cdae7f1bf84b01e74)
  (arrays `D_f{0,2,2}_r1`, `D_f0_r0`, `G`, `window`, `NMAX`) and `data_5003.json` (sha256 4949f8ae625d1d615a8c88f2b39d28c16e4dfe3c07c46dc9342e0719a80ad9c3; `CM`, `M`, `NMAX`, `H`, `units`).
* In this repository: `intake/raw/research/sage_2026-10-24/{forward_zeros/zeros_5003.json, zeros_20021.json, zeros_50021.json, joint_weil/lfun_zeros.json}`; `compute/receipts/2026-10-25_dual_remainder/{farzeros_5003_all.json, forms_5003_19.json}`;
  `compute/receipts/2026-10-26_far_left_zeros/data/{zeros_P3a_eta_20021.json, zeros_P3b_eta_20021.json, zeros_P3a_eta_50021_merged.json, zeros_P3gap_eta_50021.json, zeros_P3b_eta_50021.json}`.
* Nothing else outside the repository.

## Run order (the agent's; reconstructed from the file times, the logs and the scripts' headers; the logs record a command line only where `time` was used)
1. `nice -n 10 sage l5_extend_rows.sage 5003 20000 4` and `... 5003 410000 4` (10:12; theta series of the three CM cells to n; gate: M(n) equals the cache on n <= 7560, the four rows equal exactly) -> `rows_ext_5003_20000.npz`, `rows_ext_5003_410000.npz`.
2. `nice -n 10 sage -python l5_pencil.py` (10:17; pencil Grams from the rows by the Hecke relations, maps M1, M2, refinements (i), (ii), eta and P_0, l = 2, 3 where the indices allow; needs `rows_ext_5003_410000.npz`) -> `pencil_5003.npz`.
3. `sage -python l5_mpcheck.py` (10:19; floats against mpmath at one point). `nice -n 10 sage -python l5_weil.py 5003` (10:24; 7 min 32 s; contour shift at X = 5; needs `rows_ext_5003_20000.npz`) -> `weil_5003.npz|json`;
   `nice -n 10 sage -python l5_weil_x6.py 5003` (10:28; the same at X = 6, step 0.02) -> `weil_5003_x6.npz|json`. `sage -python l5_strip.py` (10:25; the limit-compatible form (iv) at the three levels, fixed spans; needs `weil_5003.npz`) -> `strip_iv.json`.
4. `sage -python l5_analyse.py x` (10:28; any argument selects the X = 6 file as the second evaluation; reads `weil_5003.npz`, `weil_5003_x6.npz`, `pencil_5003.npz`, the receipt's `forms_5003_19.json`) -> `analysis_5003.json`; `sage -python l5_kappa.py` -> `kappa_5003.json`; `sage -python l5_decomp.py` (10:30) -> `decomp_5003.json`.
5. The binned arb evaluation (the receipt dual_remainder's `dr_forms.py` with the window shortened): `L5FRAC=<f> sage -python dr_forms_frac.py <p> <MF2> 400` (PREC = 400; the binnings default to MF2-2, MF2-1, MF2), with f = (support 2a)/log N, i.e. f = log 46/(4 log N) for a = L/8 (MF2 = 17),
   log 46/(2 log N) for a = L/4 (MF2 = 18), log 46/log N for a = L/2 (MF2 = 18); the 5003 values f = 0.25 and 0.5 are L/8 and L/4 (log N = log 46 there; the L/2 form is the receipt's `forms_5003_19.json`). Order and times: 5003 L/4 (10:32), 5003 L/8 (10:34), 20021 L/8 (10:37), 50021 L/8 (10:39), 20021 L/4 (10:42),
   50021 L/4 (10:46), 20021 L/2 (10:50), 50021 L/2 (10:53); each 2 - 3 min, nice 10. Then `sage -python l5_binned_cmp.py` (10:35; the 5003 binned against the contour shift at L/4, L/8) -> `binned_cmp.json`.
6. P2: `sage -python l5_p2_binned.py` (10:46; reads every `forms_*_frac*.json` present) -> `p2_binned.json`; `sage -python l5_p2_mp.py` (mpmath, dps 110, from the 400-bit strings; run at 10:46 on the six forms then present and at 10:53 on all eight) -> `p2_binned_mp.json`;
   `sage -python l5_p2.py <p>` for p = 5003, 20021, 50021 (10:53; the located far zeros of the far_left_zeros receipt on the fixed spans, single-zero weights and the located far-zero form, mpmath dps 60; grid 2^16) -> `p2_<p>.json`.
7. `sage -python l5_highzero_check.py` (10:54; the 50021 high-zero weight against the grid) and `sage -python l5_highzero_mp.py` (10:55 - 10:59; mpmath dps 50 with oscillation-resolved pieces).
8. `sage -python l5_tables.py` -> `tables.md` (T1 - T6); the agent then added by hand the T6 caveat and T7 (the mpmath P2 table) to `tables.md` (11:00).

## Scripts last written / outputs of earlier versions
* `l5_p2.py` was rewritten at 10:53:54 (grid 2^16 instead of 2^13: the 2^13 grid aliases above height 6600 at a = L/2); the outputs of the earlier version, with the 10:46 logs of `l5_p2_binned.py` and `l5_p2_mp.py`, are kept as `data/superseded/` (the earlier script is not kept).
* `l5_p2_binned.py`'s kept output (`data/p2_binned.json`, 10:46:19) predates the three L/2 forms; run again at packaging it gives the same L/8, L/4 entries and adds the four L/2 entries (`data/rerun_packaging/p2_binned.json`).
* No kept script has a file time later than the first run that used it, except those named above.
