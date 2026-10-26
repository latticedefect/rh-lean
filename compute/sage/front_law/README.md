# compute/sage/front_law/ -- the scripts of the front-law experiment (2026-10-26; hints register C4 = H11, H10, H2, with H9, H12)

The experiment is `compute/receipts/2026-10-26_front_law/` (`RUN.md`, `RESULTS.md`, `proposal.md`). The driver `compute/sage/front_law.py` is the cheap
closed-form part at one level. **The whole run is Python (numpy / scipy / mpmath) except `build_level.sage`, so the driver is `front_law.py`, not `.sage`.**
Run every Python script with Sage's Python (`sage -python`, SageMath 10.9: numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1) so the library versions are the receipt's.

The agent's scripts here are copied **unchanged** (sha256 in the receipt's RUN.md); three files are new at packaging and say so in their first line:
`fl_c_table.py`, `fl_record_check.py` (and the driver one folder up). Nothing in this folder is run by importing it from the driver except
`fl_common.py` and `fz_common.py` (libraries).

## Layout the scripts expect
They were written for one scratch folder, with `HERE` = the script's folder:
* `HERE/rows_<p>.npz` and `HERE/fix_<p>.json` for the levels built here (10007, 100019, 29033, 29123, 29147, 29201, 29231, 29303);
* `HERE/../exp_sector_split/` for 167 and 1013 and for the PARI table and the sector zeros: `rows_167.npz`, `rows_1013.npz`, `leta.npz` (L(eta, 1 + it), t <= 40.6, step 0.001),
  `zeros_<p>.json` (p = 167, 1013, 5003, 20021, 50021). These are the `sector_split` scratch files, sha256 as in that receipt's RUN.md (checked at packaging: `rows_167.npz` 464ec791..., `rows_1013.npz` 9c07fcf8...,
  `leta.npz` f1951364..., `zeros_<p>.json` as its `data/`); the receipt `compute/receipts/2026-10-26_sector_split/` on branch `exp/sector-split` says how they regenerate (`sage compute/sage/sector_split.sage <p> NCPU 16000 <QV>`
  for the two `rows_*.npz`, `ss_leta.sage` for `leta.npz`, `ss_zeros.py` for the zeros);
* the cached rows `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz` (absolute path `fl_common.NP` =
  `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz`), read only; nothing is copied from `new-physics`.
So to rerun: make a work folder `W/exp_front_law/` holding these scripts, and `W/exp_sector_split` (a symlink or a copy of the sector-split scratch folder).

## Run order (the agent's; times from the agent's logs, one machine at load 4-9)
1. `sage build_level.sage p NCPU NMAX > build_<p>.log` for the new levels: `10007 3 14920`, `100019 4 148360`, and the six C(p) levels `29033 3 43080`, `29123 3 43240`, `29147 3 43240`,
   `29201 3 43400`, `29231 3 43400`, `29303 3 43560` (NMAX as in the agent's `build_<p>.log`, which are in the receipt's `log.txt`). Output `rows_<p>.npz` (the rebuild at packaging is byte-identical to the agent's).
2. `sage -python fl_fix.py p` for each new level (the Frobenius-fixed cell of the dual by A-independence, `fix_<p>.json`, 1-4 min).
3. `sage -python fl_main.py p` for p = 167, 1013, 5003, 10007, 20021, 50021, 100019: P1 (E three ways), P2 (displacement identity against the sector zeros), P3 (edge theta, C and k at t = 1), F2, saturation
   -> `main_<p>.json/.log` (30-60 s each; the new levels recompute their sector zeros by QR on eight bands).
4. `sage -python fl_law.py` (the closed-form fronts, `law.json/.log`), `fl_odd_probe.py` (the nodes of Im E), `fl_odd.py` (post-hoc two-shell law, `odd.json/.log`),
   `fl_verify.py` (mpmath checks at 5003; imports `fl_odd`, which runs it), `fl_leanfront.py` (the front certified by the sealed `norm_F_sub_L_le`, `leanfront.log`).
5. Xi_p (the register's hypothesis): `fl_lstar_line.py` (Lambda_* on the line and its zeros, `lstar_line.npz`, ~40 s), `fl_xi_grid.py p 4` for p = 5003, 10007, 20021, 50021, 100019 (`xi_grid_<p>.json`,
   220-900 s each), then `fl_xi_pairs.py 20` and `fl_xi_pairs.py 26` (the collision criteria A, AK, B, B4, C; `xi_pairs_<T>.json/.log`).
6. `sage -python fl_tables.py` (-> `tables.md`).
Exploratory, kept: `peek.py` (reads array heads of the cached rows; ran BEFORE `proposal.md`, 09:35), `fl_try.py`, `fl_try2.py` (first checks of the edge theta and E), `fl_xi_speed.py` (timing).
`fz_common.py` is the `forward_zeros` / `sector_split` helper (the QR split Mellin integral, `lam_mp`); byte-identical to `exp_sector_split/fz_common.py` of today's scratch folder.

## New at packaging
* `../front_law.py` (the driver): one level, the cheap part. `FL_ROWS=<folder of rows_<p>.npz> [FL_FIX=<cell>] [FL_OUT=<folder>] sage -python compute/sage/front_law.py <p>` from the repository root.
  It checks the window, I1 (E against the Lean's three-piece form), I3 (the product form of the edge theta), I4 (E = 2C K_{s-1}(2X)) and the C(p) value for p mod 27, and prints a rule for those only.
* `fl_c_table.py DIR [p ...]`: the C(p) table from the driver's `fl_driver_<p>.json`.
* `fl_record_check.py`: |F - L(eta)| from E at s = 0.55 and 0.557 + 0.011i against the two places in the record that quote it; and the sealed `norm_F_sub_L_le` bound at t = 0 over p in [108, 1e6].

## Inputs by exact path (new-physics inputs: named, never copied)
* `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz`, `rows_20021.npz`, `rows_50021.npz` (keys `G`, `D_f<cell>_r1`, `aeta`, `sig`, `window`, `NMAX`; the cells 0, 2, 2).
* `sector_split` scratch (see above). Nothing else outside the repository.
