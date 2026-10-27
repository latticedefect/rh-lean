# compute/sage/far_left_zeros/ -- the agent's scripts for the far-left-zeros experiment (LIVE_PROOF 0.4 items 7 and 10; hints H78, H82, H84, new H85; Tom's "is the far left windows just 2 and 3")

Receipt: `compute/receipts/2026-10-26_far_left_zeros/`. The cheap part is the driver `compute/sage/far_left_zeros.py` one level up. **It is a `.py`, not a `.sage`: the run is Python (numpy, mpmath) and Sage is used only for
r_K** (`QuadraticField(-3)`, `ideals_of_bdd_norm`, `kronecker_symbol`, `divisors`), so it is run with `sage -python` (Sage 10.9: Python 3.14.3, numpy 2.4.4, mpmath 1.4.1):

    [FL_OUT=<folder>] sage -python compute/sage/far_left_zeros.py        (about 35 s; from the repository root)

It imports `fl_core.py` and `fl_rows.py` from this folder unchanged, checks (1) the three cached eta rows, (2) I5 over its whole range at 5003, 20021, 50021, (3) the r_K sieve against Sage, (4) P1 (the 23 receipt zeros at 5003, two grids, floats against mpmath) and
(5) P2 (the I5 series alone), and ends with a rule (6 items, never set by hand) that prints `CHEAP PART ...: hold` or `FAIL`. It refuses to overwrite an `fl_rule.json` already in the output folder (a rerun is a new dated folder).
Everything else (P3, P4, P5, E1 - E3, the limit E2 / E2b) is the scripts below.

Every file here except `README.md` is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`; `cmp` at packaging); none was edited. The scripts read and write in the **current directory** (`zeros_<tag>.json`, `weights_<p>.json`, `log` by shell redirection):
run each with cwd = a work folder holding copies of these scripts (`sage -python` for the Python ones, `sage` for `fl_rk_check.sage`). The agent's `*.sage.py` and `__pycache__` are not kept.

## Hard-coded paths (read before running)
* `fl_rows.py`: `ROWS = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"` (the three cached rows, read in place, never copied; see below).
* `fl_analyse.py`: `R = "/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-25_dual_remainder/"` (the main checkout's copy of the `dual_remainder` receipt, for `farzeros_5003_5_20_1200.json`) and the same `rows_5003.npz` path for the photon row. Packaging ran a COPY with
  this one line pointing at the worktree's `compute/receipts/2026-10-25_dual_remainder/` (the same file, same bytes); the packaged script is untouched. `fl_weights.py` takes the receipt's `farzeros_5003_all.json` as an argument (the validation run).
* No other script has a hard-coded path. `fl_limit.py` and `fl_qinf_classes.py` import `sage.all` (run them with `sage -python`).

## Inputs by exact path (new-physics inputs: named, never copied)
* `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532), `rows_20021.npz` (d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad),
  `rows_50021.npz` (6ee88cc2cacf2fc2893118e34a0b02c799c8b5ea83839d0cdae7f1bf84b01e74). Arrays used: `D_f{0,2,2}_r1` (the dual row D_Sage; the Frobenius-fixed cell fix = 0 at 5003, 2 at 20021 and 50021, from `afe_<p>.log` of the rows' own run) and `cusp[0]` (the photon row, P5 at 5003).
* In this repository: `compute/receipts/2026-10-25_dual_remainder/farzeros_5003_5_20_1200.json` (the 23 receipt zeros) and `farzeros_5003_all.json` (the validation of the weight code, `fl_weights.py`, `weights_test_5003.json`).
* Nothing else outside the repository.

## Run order (the agent's; reconstructed from the file times, the `meta` field of every `zeros_*.json` and the scripts' headers; the logs record no command line)
`fl_run.py KIND P X0 X1 Y1 CW CH TAG [HCAP] [YSTART]` locates the zeros of one series in the box [X0, X1] x (1e-4 CH, Y1] on cells CW x CH (argument principle with adaptive boundary sampling, recursive bisection, Newton) and writes `zeros_TAG.json`; KIND = `eta` (the cached row), `i5` (the ideal-count series), `photon`.
1. `fl_rk_check.sage` (r_K sieve against Sage; `log_rk_check.txt`).
2. P1: `fl_run.py eta 5003 5 20 1200 1 10 P1_eta_5003`; the second grid `fl_run.py eta 5003 5 20 1200 0.75 7.3 P1_eta_5003_grid2 0.2`; the real-axis minimum of F on [4, 40] (`log_P1_realaxis.txt`, from an inline command, no script kept; the driver recomputes it); `fl_mpcheck.py zeros_P1_eta_5003.json`.
3. P2: `fl_run.py i5 5003 5 20 1200 1 10 P2_i5_5003`; `fl_mpcheck.py zeros_P2_i5_5003.json`.
4. P3b: `fl_run.py eta 20021 19.787234 126.638298 4748.94 3.957447 39.574468 P3b_eta_20021`; `eta 50021 49.361702 315.914894 11846.81 9.87234 98.723404 P3b_eta_50021`; `eta 5003 5 32 1200 1 10 P3b_eta_5003`; the `i5` versions with the same boxes (`P3b_i5_<p>`).
5. P3a: `fl_run.py eta 20021 5 20 4748.94 1 10 P3a_eta_20021` (run twice; the second, `..._rerun`, is bit-identical); `i5 20021 5 20 4748.94 1 10 P3a_i5_20021`, `i5 50021 5 20 11846.81 1 10 P3a_i5_50021`; the 50021 eta box in six height chunks (nice 5, in parallel; the first single-process attempt was
   killed, `log_P3a_eta_50021_killed_first_attempt.txt`): `fl_run.py eta 50021 5 20 Y1 1 10 P3a_eta_50021_c<k> 0.5 YSTART` with (YSTART, Y1) = (0.001 / none, 1970.001), (1970.001, 3940.002), (3940.002, 5910.003), (5910.003, 7880.004), (7880.004, 9850.005), (9850.005, 11846.81); `fl_merge.py`.
   The gap box: `fl_run.py eta 50021 20 49.361702 11846.81 1 10 P3gap_eta_50021` and the `i5` version. `fl_compare.py zeros_<eta>.json zeros_<i5>.json` for the six pairs (`log_compare_i5.txt`).
6. P5: `fl_run.py photon 5003 5 20 1200 1 10 P5_photon_5003`. E3: `fl_run.py eta 5003 20 29.31 30000 1 10 E3_high_eta_5003`.
7. P4: `fl_weights.py N weights_<p>.json <zeros files>` with (N, files): (46, E3 + P3b_eta_5003), (185, P3a_eta_20021 + P3b_eta_20021), (463, P3a_eta_50021_merged + P3b_eta_50021 + P3gap_eta_50021), and (46, E3) -> `weights_E3_5003.json`, and the validation (46, the receipt's `farzeros_5003_all.json`)
   -> `weights_test_5003.json`; then `fl_weights_mp.py N weights_<p>.json K [validate]` with (46, 3), (185, 4, validate), (463, 4, validate) (mpmath dps 60 for the zeros float64 cannot resolve); `fl_proxy.py N weights_<p>.json` (the saddle-point proxy that ranks them; prints only).
8. E2, E2b (the limit): `sage -python fl_limit.py` (-> `limit_E2.json`, 12 s), `sage -python fl_qinf_classes.py` (-> `qinf_classes.json`, 13 s).
9. `sage -python fl_analyse.py` -> `analysis.json`, `tables.md` (reads every json above).

## Scripts last written after some of the runs they produced
The file times show that `fl_core.py` (last written 20:57:31) and `fl_run.py` (20:58:54; it added the `YSTART` argument and the `ystart` field of the json, which is why the earlier `zeros_*.json` have none) were edited after most of the runs; the earlier versions are not kept and the agent's report does not mention it.
The agent's second 20021 run (`..._rerun`, 20:58:36, after the `fl_core.py` edit) equals the first (20:51:43) bit for bit. At packaging every one of these runs was repeated with the kept (final) versions in a work folder and compared with the agent's json (receipt `RUN.md`, `data/rerun_packaging.txt`).
