# compute/sage/w_in_strip/ -- the agent's scripts for the W-in-the-strip experiment (LIVE_PROOF 0.4 items 8 and 9, hints H79, H80, H81, H82; Tom: "w in the strip should be obvious is the connextion holds")

Receipt: `compute/receipts/2026-10-26_w_in_strip/`. The closed-form part is the driver `compute/sage/w_in_strip.sage` one level up: it is `wis_nodes.sage` (below) as a function, plus the rows, the closed forms of g+-
at real u, the comparison with mpmath, the line test and a rule for those items only. It was RERUN at packaging at p = 5003 and 20021 (and with TTOP 52.6 at 5003, 70.6 at 20021); see the receipt's `RUN.md`.
Every other file here except `cross_sigma_delta.py` (new at packaging, run) and this `README.md` is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`; `cmp` at packaging); none was edited.
Not kept: the agent's preparsed `*.sage.py` (Sage writes them beside a `.sage` file), `dbg.sage.py` (a probe of Sage's ball-polynomial evaluation at 256 bits at the 5003 band-9 angle, whose source `dbg.sage` was not
saved and whose output was not saved), and the empty `ctrl_jobs.out`, `ext_jobs.out`. `fl_common.py` and `fz_common.py` are byte-identical to `compute/sage/front_law/` (cmp at packaging) and `ss_control.sage` to `compute/sage/sector_split/`;
they are not copied again.

The scripts were run by hand in ONE scratch folder `exp_w_in_strip/` (cwd) and read and write next to themselves. **Run each with cwd = a work folder that holds a copy of these scripts plus `fl_common.py` and `fz_common.py`
from `compute/sage/front_law/`** (the Python scripts import both from cwd; `sage -python` is the interpreter for the `.py` files, Sage 10.9: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; they set `sys.dont_write_bytecode`,
or run with `PYTHONDONTWRITEBYTECODE=1`, so that no `__pycache__` is written into the repository).

## Inputs by exact path (new-physics inputs: named, never copied)
* `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532) and `rows_20021.npz`
  (sha256 d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad), read in place through `fl_common.load(p)` (`G[1][1]` = S, `D_f<c>_r1` = D with c = 0 at 5003 and 2 at 20021, `aeta`). The scratch `inp_eta_<p>.npz`
  that `wis_prep.py` writes hold S, D, a as int64 (all three integer-valued, checked) and are left out of git.
* the `sector_split` control vectors: `ctrl_5003.npz` (sha256 906bbb1598701af478a0d4b2122b2ae87fe641c3624afa83d513ef5edd57c55a; 771,094 bytes; the same bytes as the `sector_split` receipt's file, which `ss_control.sage 5003 NCPU 8000 3`
  of `compute/sage/sector_split/` writes, rng seed 20261026 + p; it reads `../exp_hecke_generator/level_5003.npz` of that run). `wis_prep_ctrl.py` turns its three seeds (raw and bal) into `inp_ctrl<k><raw|bal>_5003.npz` with no window and no target (tw = 0).
* `wis_cancel.py` reads `zeros_<p>.json` of the `sector_split` receipt (`compute/receipts/2026-10-26_sector_split/data/zeros_5003.json`, `zeros_20021.json`; the agent's copy of the path is the main checkout's, the same bytes) for the 39 / 40 off-line zeros of Lambda_S.
* `wis_pari.sage` calls PARI (`lfuncreate(x^3-2)`) through Sage; `wis_confirm*.py`, `wis_polya.py`, `wis_mech.py` use mpmath only.
* `cross_sigma_delta.py` (new) reads `compute/receipts/2026-10-26_shell_lattice/data/sl_5003.json`, `sl_20021.json` and this receipt's `data/mech.json`, `shell_<p>.json`.

## Run order (the agent's; from the file times, the scripts' headers, `ctrl_jobs.sh`, `ext_jobs.sh` and the logs; no log records a command line)
1. `sage -python wis_prep.py 5003 20021` -> `inp_eta_5003.npz`, `inp_eta_20021.npz` (13:05).
2. `sage wis_nodes.sage inp_eta_<p>.npz nodes_eta_<p>.npz [PREC]` for p = 5003, 20021 at 256 bits and, with `384` as PREC, `nodes_eta_<p>_p384.npz` (11 - 22 s each); `sage -python wis_preccheck.py 5003 20021` -> `preccheck.log`
   (the 256- and 384-bit midpoints agree to the last float64 bit). The driver does steps 1 - 2 in memory (`W_SAVE_NODES=1` writes the npz).
   NB: `wis_nodes.sage` and `wis_zeros.py` carry the environment variables `WIS_TTOP`, `WIS_S0`, `WIS_NS`, `WIS_TMAX`, `WIS_OUT` that `ext_jobs.sh` uses; their file times (13:18:42) are later than the first runs that used them (13:09 - 13:14), so the copy here is the
   FINAL version and the first runs were made with an earlier one without those variables (the defaults reproduce them; not checkable beyond that).
3. `sage -python wis_check.py p` for p = 5003, 20021 -> `check_<p>.json/.log` (band-edge continuity; nodes against the mpmath incomplete-Gamma closed form and the Lean three-piece form at 8 points; the line test against `fl_common.E_line`; 47 s at 5003).
4. `sage ss_control.sage 5003 NCPU 8000 3` of `compute/sage/sector_split/` regenerates `ctrl_5003.npz` (listed above); `sage -python wis_prep_ctrl.py` -> `inp_ctrl*`.
5. `sage -python wis_zeros.py eta_5003` and `... eta_20021` -> `zeros_eta_<p>.json/.log` (P1: cell winding on a 0.02 grid in 0.01 <= Re s <= 1.99, 0.02 <= t <= 39.98, Newton, on-line sign changes; 2 s each).
6. `sage -python wis_confirm.py eta_20021 20021`, `sage -python wis_confirm.py eta_5003 5003 0.04248701865994116 32.87941584259846` (the second adds the mpmath confirmation of the 5003 off-line E- zero, 265 s) -> `confirm_eta_<p>.json/.log`.
7. `sh ctrl_jobs.sh` (six control runs: `sage wis_nodes.sage inp_ctrl<k><raw|bal>_5003.npz ...` then `sage -python wis_zeros.py ctrl<k><raw|bal>_5003`) -> `nodes_ctrl*.log`, `zeros_ctrl*_5003.json/.log`.
8. `sage -python wis_polya.py` -> `polya.json/.log` (P4; 31 s). `sage -python wis_shell.py 5003`, `... 20021` -> `shell_<p>.json/.log` (P2, P3). `sage -python wis_cancel.py 5003`, `... 20021` -> `cancel_<p>.json/.log` (P5).
9. `sh ext_jobs.sh` (the excursions: nodes to t <= 70.6 at 20021 and t <= 52.6 at 5003 at 384 bits; the wide-strip zeros -1.99 <= Re s <= 3.99 at t <= 40; the zeros to t <= 69.98 and 51.98); the 256-bit copies `nodes_eta_20021_t70.npz`,
   `nodes_eta_5003_t52.npz` were written at 13:20 - 13:21 by a command that `ext_jobs.sh` does not list (`ext_jobs.sh` has only the 384-bit lines); by their logs they are the same call without the PREC argument (an inference) -> `nodes_eta_*_t70*.log`, `nodes_eta_*_t52*.log`, `zeros_eta_*_wide.json`, `zeros_eta_*_t70.json`, `zeros_eta_*_t52.json`, `preccheck_ext.log`.
10. `sage wis_pari.sage` -> `pari_check.log` (L(eta) from PARI against `wis_common.lam_eta_mp`). `sage -python wis_mech.py` -> `mech.json/.log` (post hoc). `sage -python wis_confirm2.py` -> `confirm2.log` (mpmath at the zeros outside the box).
11. `sage -python wis_tables.py` -> `tables.md` (reads the json above).

## New at packaging
* `../w_in_strip.sage` (the driver): `[W_OUT=<folder>] [W_SAVE_NODES=1] sage compute/sage/w_in_strip.sage p [TTOP]` from the repository root, p = 5003 or 20021; refuses to overwrite a `wis_rule_<p>.json` in the output folder; tees `wis_driver_<p>.log`.
* `cross_sigma_delta.py`: the run's Sigma = c14 + c41 and Delta = c14 - c41 against the closed forms of the `shell_lattice` receipt (a packaging cross-check, not the agent's): from the repository root,
  `sage -python compute/sage/w_in_strip/cross_sigma_delta.py compute/receipts/2026-10-26_w_in_strip/data`.
