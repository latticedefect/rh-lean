# front_law -- 2026-10-26

## Proposal
- QUESTION: Hints register C4 (H11, H10, H2, with H9, H12; LIVE_PROOF 0.4 item 1): is the front (5.2, 10.5, > 20 at p = 5003, 20021, 50021) predicted by the collision condition (a level zero leaves the line at the first height where the level error |R_k - L_*|, rate e^{-4 pi sqrt p/108}, exceeds half the gap between an L(eta_0) zero and the nearest Ward zero of E at 2 or 3), and does Hermite-Biehler across the level's line plus pinning give the same growth in p? Tom (2026-10-26): "run c4 and c5 something is missing". The agent's own question: is there an identity for where a finite level stops copying its limit, from the level's own data: (a) the displacement of each level zero from its limit position in terms of the level error E, (b) a closed form for E from the edge structure of the level (window N = p // 108, the coefficients past the window, the dual), (c) the front at any tolerance as a function of p, tested at levels not used to derive it; the register's collision condition for the symmetric photon level Xi_p is tested as stated beside it.
- HYPOTHESIS: Register: the measured off-line pairs (L(chi_-3) 11.25 / E_2 11.33 at 5003; 15.70 / 15.86 at 20021) are exactly the pairs whose gap is below the level error at their height, none missed, and the predicted front matches the measured one at the three cached levels and at two new ones (p ~ 10007, 100019) to within one zero spacing. The agent's derivation before the run (proposal.md D1-D3): each sector zero moves by -Re E (Lambda+) or -Im E (Lambda-) divided by |Phi| phi' (phi' the archimedean term of the sealed level explicit formula); E(s) = Lambda_S - Phi is the Mellin transform of the edge theta g = theta_S - 6 theta_target (the sealed F_sub_L_eq rearranged); if g ~ C t^-k e^{-X(t+1/t)}, X = 2 pi sqrt(p)/108, then E = 2C K_{s-k}(2X), whose turning point t = 2X = 4 pi sqrt(p)/108 = 0.1164 sqrt(p) (not 0.0741 sqrt(p)) and whose relative error saturates above it; C and k read at t = 1 only; the register's 0.0741 sqrt(p) is the ||1/Gamma|| ~ e^{pi t/2} heuristic with the curvature dropped.
- REFUTES: Register: an off-line collided pair whose gap exceeds the level error at its height, an on-line pair whose gap is below it, or a predicted front off by more than one zero spacing at a new level. Agent (proposal.md): P1 E three ways disagreeing by more than 1e-8 (1e-6 above t = 30); P2 predicted/measured outside [0.9, 1.1] for a zero with 1e-10 < |dev| < 1e-3, refuted by a factor 2; P3 |log residual| > 0.5 on [1/3, 3] at any level, refuted by a sign change of g on [1/2, 2] or |r| > 2; P4 a predicted front off by more than one mean zero spacing (0.5 - 0.9) at the five old levels or at the two new ones (the register's 0.0741 sqrt(p) and the sealed Lean bound scored on the same table); P5 (register's) an off-line pair with error below the threshold, or an on-line pair above it; HB: whether the front law uses anything HB supplies. Packaged driver (closed-form part only): the window, I1, I3, I4 or the C(p) value for p mod 27 failing at a level.
- NODES: RH_CMStrip_strip_zeros_light_up, RH_CMStrip_strip_tendsto, RH_CMStrip_norm_F_sub_L_le, RH_CMStrip_F_sub_L_eq

The full proposal, written before any run (`proposal.md` last written 2026-10-26 09:40:38; `peek.py`, which only reads array heads, ran at 09:35:08, before it, and says so in the proposal's title line; the first computation, `build_level.sage`, is dated 09:42:51), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, the same as the block at the top of `compute/sage/front_law.py`. The NODES line is the register's C4 block plus `F_sub_L_eq`, which proposal.md names and reads. The pre-registration of the C(p) test, `c_prediction.md` (written 10:06:33, before the six new levels were built, 10:07:06 to 10:17:44), is in this folder.
Register: `dag/plans/2026-10-26_hints_register.md` C4 (hints H11, H10, H2, with H9 and H12; H79 is new from this run); LIVE_PROOF.md section 0.4 item 1 (new item 8), section 0.5.

## How this receipt came to be (read first)
- The run happened on 2026-10-26 (scratch files timestamped 09:35 to 10:37; computations 09:43 to 10:36, about 53 min; "about 50 min of wall time on at most 4 workers, load 4-9 from a second experiment" by the agent's count), executed by an agent in a scratch folder outside this repository (`.../scratchpad/exp_front_law/`), by hand, script by script. The earlier runs of the day were Opus agents; the model of this one is not recorded in its files. The data (json), logs, proposal.md, tables.md and the numbers of RESULTS.md are the agent's. The agent notes that the project's Write-tool hook blocks writes outside the repository, so every file was written from the shell into the scratch folder. **The closed-form part was rerun at packaging with a new driver, and every one of the agent's scripts, except the four exploratory ones, was rerun unchanged in a work folder and reproduces the saved outputs** (below).
- **Command lines.** Only `build_time.log` records command lines (`sage build_level.sage 10007 3 14920 > build_10007.log 2>&1` and `sage build_level.sage 100019 4 148360 > build_100019.log 2>&1`, with `time`). The rest are reconstructed from each script's header (`fl_fix.py p`, `fl_main.py p`, `fl_xi_grid.py p NP`, `fl_xi_pairs.py TMAX`) and the file times; the NMAX of the six C(p) levels is in their build logs; NP of `fl_xi_grid.py` is not recorded (the logs give 218, 371, 497, 382 and 896 s for 5003, 20021, 50021, 10007 and 100019, run partly in parallel). No log records a version; the machine at packaging has SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1 (`sage -python`); that the run used these is an assumption, not a record.
- **`c_test.log`** (the C(p) test on the six new levels) was written by an inline command: no script for it is kept. The packaging driver and `fl_c_table.py` reproduce its six values of C to every printed digit (25.97627, -26.09677, 18.84643, -18.86388, -39.22436, -39.29702).
- **File times against outputs.** `fl_main.py` (09:56:44) is newer than the first six `main_<p>.json` (09:48:45 to 09:51:18; only `main_100019` at 09:57:25 is later), so the file on disk is not the one that produced those six; the rerun with the file on disk reproduces all seven exactly. The rest of the scripts predate their outputs. The stdout of `fl_odd_probe.py`, `fl_try.py`, `fl_try2.py`, `fl_xi_speed.py` and `peek.py` was not saved (the probe's output was regenerated at packaging, `data/rerun_fl_odd_probe.txt`).
- `compute/sage/front_law.py` is **new at packaging** (the agent's code has no single script for the cheap part), Python and not Sage; the agent's scripts are copied **unchanged** into `compute/sage/front_law/` (sha256 below; `README.md` there gives the run order and the inputs). New at packaging: `fl_c_table.py`, `fl_record_check.py` and the driver.
- **Rerun at packaging**, from the repository root with `sage -python`, outputs in scratch (`FL_OUT`), load 3 - 6 on 15 cores:
  - **the driver** `compute/sage/front_law.py p` with the rows rebuilt by the agent's `build_level.sage` (arrays and bytes **identical** to the agent's `rows_<p>.npz`, all eight): p = 10007 (84 s), the six C(p) levels 29033, 29123, 29147, 29201, 29231, 29303 (135 s each) and 100019 (242 s), the dual cell scanned (not given). Rule: `holds` at 10007 and at the six C(p) levels; **`FAILS` at 100019 on one line only**, I1 (E by the edge Mellin integral against the Lean's three-piece form to 1e-8): 3.3e-8, 4.0e-8, 1.8e-8 at t = 0.5, 4, 9, the same numbers as the agent's own table T2 (3.3e-8, 4.0e-8, 1.8e-8), which the agent set aside as a "resolution limit" (the proposal's line P1 was 1e-8); the Bessel closed form agrees with E at 100019 to 2.0e-8, 2.7e-8, 9.3e-9 with k = 1 (the agent's T2 uses the k read at t = 1, 1.0002, and shows 3e-6 to 2e-4); the window, the product form (residual 2.4e-4) and C = -108.78, |C|/sqrt(p/108) = 3.57453 (3.5745 registered) pass. The cause of the 3e-8 is not diagnosed here. At 10007: E against the Lean form 7.7e-14, 1.3e-13, 1.6e-14; against 2C K_{s-1}(2X) 4.2e-6, 6.0e-6, 1.8e-5; |C|/sqrt(p/108) = 2.38863. The C(p) table (`data/fl_c_table.txt`): the six unseen levels against the value pre-registered for p mod 27 differ by 5.9e-7 (29033, 29303), 2.6e-6 (29147, 29201), 1.8e-6 (29123, 29231); pass line 1e-3. 10007 is not an out-of-sample test: it is one of the five levels from which the four values were read.
  - **the agent's scripts unchanged**, in a work folder with the sibling layout (`../exp_sector_split` a symlink to the sector-split scratch folder), outputs against the agent's saved ones by script (`data/rerun_compare.txt`): `build_level.sage` at the eight new levels (rows byte-identical, logs equal except timings), `fl_fix.py` at 10007 and 100019, `fl_main.py` at 167, 1013, 5003, 10007, 20021, 50021, 100019, `fl_law.py`, `fl_odd.py`, `fl_verify.py`, `fl_leanfront.py`, `fl_lstar_line.py` (arrays equal), `fl_xi_grid.py 5003 4` (json equal; 308 s against the agent's 218 s), `fl_xi_pairs.py 20` and `26` on the agent's grids for the other four levels, and `fl_tables.py` (`tables.md` **byte-identical**): every json equal with a maximum relative difference of 0, every log equal after removing the time stamps. Not rerun: `fl_xi_grid.py` at 10007, 20021, 50021, 100019 (the agent's grids were used; 6 - 15 min each); the six `fl_fix.py` for the C(p) levels (the driver scans the same test and chooses the same cell, error 1.8e-18 etc.); the four exploratory scripts.
  - new at packaging, not a rerun: `fl_record_check.py`, part 1 (|F - L| from E against the two places in the record that quote it: LIVE_PROOF l.1266, 6.8e-5, 1.3e-8, 1.8e-12 at s = 0.55: from E 6.820e-5, 1.268e-8, 1.821e-12; and forward_zeros RESULTS.md l.38, at 0.557 + 0.011i, 6.73e-5, 1.24e-8, 1.76e-12: from E 6.786e-5, 1.256e-8, 1.798e-12, ratios 1.008, 1.013, 1.022); part 2 (the sealed `norm_F_sub_L_le` at sigma = 1/2, t = 0, target-theta term set to 0, its best case: over p in [108, 1e6] the bound's minimum is 8.2e3 at p = 999974, and it first falls below 1e-3 at p = 5.1e6 and below 1e-6 at p = 7.7e6; `fl_leanfront.py` itself scans only the five levels and the decades) -> `data/fl_record_check.{json,log}`.
- **Inputs read from outside this repository.** By saved scripts: `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz` (read-only, `fl_common.NP`; not copied; the dual cells 0, 2, 2); the `sector_split` scratch folder `.../scratchpad/exp_sector_split/` (`rows_167.npz` sha256 464ec7916e0c1e45a585e1b85715df8f5201d000b8c69581ddbe2ed4ed493f4b, `rows_1013.npz` 9c07fcf80ab45edb298f0d308ebb114838d102755b88c047996b034a22994439, `leta.npz` f1951364fa1541ddfce2e749c8165658cdee2d93a348fc4184b83dc29877af9e, `zeros_{167,1013,5003,20021,50021}.json` as `data/` of the sector_split receipt on branch `exp/sector-split`, e.g. `zeros_5003.json` 1aef5f5eba429914ec8f501561424a7294d206185c94b5071ede9bcbb78d9e51); sha256 matched at packaging. Read by the agent and by no script: `new-physics/openai-math/lean/OAI/Bridge/Front.lean` l.15-17 (the "t_f approx 0.074 sqrt p" docstring; at packaging l.8-60 were re-read: `hrate : forall s, ||R s - L s|| <= A exp(-c sqrt q + pi/2 |Im s|)` is a hypothesis of `zero_near_limit_or_above_front`, `front` and `zero_free_below_front`), `StrongFrontExp.lean` l.3-15, the transcript register l.133 (re-read at packaging: "[TEST] Rate e^{-4 pi sqrt p/108} against measured at 0.55 + 0.5i: 5003: 2.7e-4 / 1.0e-4; ... Front t_f approx 0.074 sqrt p: 5.2, 10.5, 16.6, 23.4", "transcript only", for the renormalised photon level), `PHOTON_RESULTS.md`, `photon_renorm.sage`, `rows_data.sage`, `rows_identities.sage`, `forward_zeros/RESULTS.md`, and the sealed Lean (`F_sub_L_eq`, `norm_F_sub_L_le`; quoted in RESULTS.md from the repository's `Theorems/` files at packaging with the lean-lsp local search). No Lean was written or built.

## Run
- commands (reconstructed as above, in the order of the file times; cwd = the scratch folder):
  1. `peek.py` (09:35, before proposal.md); proposal.md (09:40); `fz_common.py` copied from the sector-split folder (09:42); `sage build_level.sage 10007 3 14920` (09:43, 10 s), `fl_try.py`, `fl_try2.py` (first checks of g and E; outputs not kept), `sage build_level.sage 100019 4 148360` (09:44, 84 s), `fl_fix.py` at 10007 and 100019 (to 09:48).
  2. `fl_main.py p` at 5003, 20021, 50021, 10007, 1013, 167 (09:48 to 09:51), 100019 (09:57) -> `main_<p>.json/.log` (the on-disk `fl_main.py` is the 09:56 version).
  3. `fl_xi_speed.py` (timing), `fl_xi_common.py`, `fl_xi_grid.py p NP` for p = 5003 (finished 09:59), 20021 (10:06), 50021 (10:14), 10007 (10:20), 100019 (10:35) -> `xi_grid_<p>.json`; `fl_lstar_line.py` (09:59) -> `lstar_line.npz`.
  4. `fl_law.py` (09:59), `fl_odd_probe.py` (10:00), `fl_odd.py` (10:03; written after P4 failed for Lambda-: **post-hoc**), `fl_verify.py` (10:04), `fl_tables.py` (10:05, rerun at 10:36), `c_prediction.md` (10:06:33), the six C(p) levels built (10:07 to 10:17, 29123, 29231, 29033, 29303, 29147, 29201) and `fl_fix.py` at each, the inline C test -> `c_test.log` (10:19), `fl_leanfront.py` (10:08), `fl_xi_pairs.py 20` and `26` (10:36) -> `xi_pairs_<T>.json/.log`, `tables.md` (10:36), RESULTS.md (10:37).
- levels: p = 167 and 1013 (rows of the sector-split folder, N = 1, 9), 5003, 20021, 50021 (cached rows; dual cells 0, 2, 2), **10007 (N = 92) and 100019 (N = 926) built here**, and six levels for C(p) (29033, 29303 = 8 mod 27; 29147, 29201 = 14; 29123, 29231 = 17), p = 2 mod 3 all; for Xi_p (the symmetric photon level, trivial CM(-108) row with the photon constant) 5003, 10007, 20021, 50021, 100019 on t in [0.3, 26] step 0.05 (e) and the zeros of Lambda_* = Y^s Gamma(s) L_*, L_* = zeta(s) L(s, chi_-3)(1 + 2 4^-s)(1 - 3^-s + 3 9^-s) on step 0.0005.
- precision: the Brandt rows are integers stored as float64 (exact below 2^53); E and g in float64 on a rotated contour (Gauss-Legendre in u = log t); mpmath for the Lean three-piece form (30 digits + height), the K-Bessel function (30 digits) and the whole of e(t) for Xi_p (22 digits + height); the L(eta) values are the sector-split PARI table (`leta.npz`, step 0.001, t <= 40.6), not recomputed.
- versions: the logs show none (see above). At packaging: SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1.
- machine: Apple M5 Pro, 15 cores, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; shared, the agent's count load 4 - 9).
- wall time: about 53 min of computation on the file times (62 min from `peek.py` to RESULTS.md), "about 50 min on at most 4 workers" by the agent's count.
- repo commit at packaging: 84506abf5b1d99f1cd965586b02a5f868d86e937 (main, the base of branch exp/front-law; the commit that adds this folder follows it). The run itself used no code of this repository.
- log: log.txt (the agent's saved logs concatenated unchanged with headers)
- **Repairs and departures (the agent's text and the file times):** (1) the dual cell of each new level is chosen by A-independence of the split Mellin integral (`fl_fix.py`); (2) the proposal's first draft of the target dual used weight 2 and was fixed before any result (the agent: L(eta) has weight 1, Gamma_C, centre 1/2); (3) P4 pre-registered the one-shell form for Lambda- and **failed**: with k = 1 the one-shell form has Im E = 0 but Lambda- fronts exist (5.77, 11.76, 19.11, 38.29); the second shell pair (1, 4)/(4, 1) (I5) was found afterwards, from the nodes of Im E at t = pi k/log 2, and checked on the **same five levels**, so it is post-hoc; (4) the proposal's P2 pass line was a ratio in [0.9, 1.1]; the ratio is 0.980 - 1.015; (5) `fl_xi_pairs.py` scores the register's rule in four variants (A exact signed, AK closed-form signed, B register half-the-gap, B4 quarter-gap, C register literal rate); the proposal's P5 named the exact signed criterion and the half-the-gap variant; (6) the agent's text says the predicted/measured ratio was taken "over all 339 zeros"; its own table T3 sums to **267** zeros at the five levels (268 with 1013) and the rerun `main_<p>.json` confirm 267 (26, 48, 77, 72, 44).

## What was NOT done
- **H12** (the front against the hiding radius gamma^2 >= (beta - 5/6)^2 + (beta - 1/2) log N): not computed; the time went to the Xi_p test the brief named.
- **c_jm, kappa and the sign of C** are measured, not derived from the quaternion lattice (the coset decomposition of O containing Z[6 omega] + Z[6 omega] j); that is the next step if the conjecture is to become a node.
- **No Lean was written or run** (the Lean was read: `F_sub_L_eq` and `norm_F_sub_L_le` are quoted in RESULTS.md); whether Mathlib at 0df444a has the Bessel function K was not checked.
- **Xi_p was not computed at 167 or 1013** (the windows are too short) **or above t = 26.** **Lambda- at 100019** deviates from L(eta)'s phase points by less than 1e-10 up to t = 40, so there is no front to test.
- **I5 (the second shell pair) is post-hoc.** It was found after the pre-registered one-shell form failed for Lambda-, from the nodes of Im E at pi k/log 2, and was checked on the same five levels (5003, 10007, 20021, 50021; 100019 has no Lambda- deviation), not on unseen ones; its p-independent nodes are the strongest check.
- No check of the shell set beyond (1,1), (1,4), (4,1): the set {1, 4, ...} is inferred from one node frequency, log 2.
- Nothing is said about zeros of L(eta) or L_* above t = 40 (resp. 26), or about RH: the law describes how a level approaches its limit; pinning to an off-line zero of the limit would look the same.
- The quoted record's "measured" fronts F1 (5.2, 10.5, > 20) were never measured by anyone: see RESULTS.md section 1.
- Not rerun at packaging: the Xi_p grids at four levels, the six `fl_fix.py` runs for the C(p) levels (the driver's scan stands in), the four exploratory scripts.

## Files
All files kept in git are under 2 MB. **Left out of git** (`.gitignore` line `compute/receipts/**/*.npz`): `lstar_line.npz` (826,524 bytes, the agent's output of `fl_lstar_line.py`, arrays equal on rerun) and the eight `rows_<p>.npz` of the levels built here (`build_level.sage p NCPU NMAX`, NMAX as in the build logs; rebuilt byte-identically at packaging; `rows_100019.npz` is 3,028,662 bytes, above the 2 MB line anyway). The cached rows of 5003, 20021, 50021 and the sector-split files are named above, not copied; nothing was copied from `new-physics`.
sha256 of the left-out files:
```
  089f9e86ee222051c1685c5320a23dd4ff0e3f5af3ce86949ac073c1870afa4a  lstar_line.npz
  e477878f25d636156de929cf2cdb904aa8a66ed882edd9b9285a760a2ea6c91f  rows_10007.npz
  dea42715cdc2aefb1d5d356c7a96054f15d5370118baf93cb71af4a44be2cc80  rows_100019.npz
  df46f3f5e12a1b3b5196bc3d84ea3caa2e6074fd89c520c72bc246afb84cc9b9  rows_29033.npz
  e6098c7d363dff689c66929f14142468a019c5ce484291189bce39a6d4508a1e  rows_29123.npz
  2c0727c2fe050b4a6232dd283dc455be2db71ccf25fa0b37488fc11a80efbb34  rows_29147.npz
  8df9620f7c48ffbcc2c1349473415dbc741956757cf5aba61f7718ae029e8261  rows_29201.npz
  acc2ec53590f6b9c02a556dc6b6da2c5cb3a0cc30e9113098774ae586665e0fb  rows_29231.npz
  7dd0fdc22d86625d887241be43d9b659237a19582861d13e4c59dad9dce9635b  rows_29303.npz
```

In git, folder files and data/ (sha256, `shasum -a 256`, taken at packaging; the packaging-written files are marked below):
```
  b1f2418b16e7359b7e34659d564125f28f2e0936e0acb6a94d253f4c2aa7c88f  proposal.md
  eb0d79d36676a8c3facc582d7fc39f9789805a9c15cc251dd317dc06664cab0f  tables.md
  e8d4b3d3dfc7a3468bfb9cbc83a4174d4aa2c9b85a1b769e4472e907c48a35dc  c_prediction.md
  7922257b89b439134ac39183eca7723c8d077b5c574e10f01e3d99211f585143  fix_100019.json
  45cfe0429ff25226fcea0444abb7ae6816a46d797752df760b71635b0efa0107  fix_10007.json
  e590841d0c299c96c7c39cd20afef405009e85221fe6f9d8613d07e6efdc84ac  fix_29033.json
  bbeaa4dbcb5ad5e1088ce2c912fc334f5a343455e1efe8e43d8da3562ebdd9c6  fix_29123.json
  2f4d1cae41b88e9978af7b101913b914b877c9c063c481afff713c4cc50d5bcc  fix_29147.json
  0ec1269b2b108715f46b84c2a6576bb78ac487cd9f3ac17793dc426c09fdae86  fix_29201.json
  6759e03acdaf217a324eeaf3909c0623e1ac6c56adea52148ff3352bb4ffdb43  fix_29231.json
  ae8c62b27ef556582e3fdc170bba1157a33cf0d5f6e3b75857940cf8b9aa5793  fix_29303.json
  3325f589f7b2a606a79991ba7f0d97950d66aa04b33cf41cf231cd391c9992e9  fl_c_table.txt
  d98ede856def0a970672b1fbd77225c5955690202e5612579ad47fbda442216a  fl_driver_100019.json
  f3be88690cd5f87abcd40a8bff7cd9818fdada6148190581f182a550357ee73c  fl_driver_100019.log
  333d44d26819b985631321552b001a5a706a2e5298031c0549100d0dfcddfb8d  fl_driver_10007.json
  009c6d263833ae189df8f721f3d18d12d9dc2342aee529e9ebbe9bc165f44811  fl_driver_10007.log
  ced56a04b3fd781b2b658b8cd8c833c71111d3ce1f8851cdc62d475a5ef19f53  fl_driver_29033.json
  80641af1d5eddcc8d60d1465a0e80650c29d73b950e52514734f4d99e4c59632  fl_driver_29033.log
  6f9a6084becdd3054e93b50b4da28d2af30ee7e76588d0a2066c7a754b7259e7  fl_driver_29123.json
  9fe2aa151f5655c2d83d963b3f0bd7a5ff54831690cee153d9e0bf1df3fb95de  fl_driver_29123.log
  5239f8e52fdd250bd0c1f602d1fc431118793df7bd3107b0cfd121301c31c286  fl_driver_29147.json
  46d4b92bbf2319aac2f1aa2c56a7b09d1d8e38fc85d1da5279579c2fb403212a  fl_driver_29147.log
  375554cd92d1e3f017578b47344931e55ea08c2e2ed8fcd2b1f96417c21705ae  fl_driver_29201.json
  98df9596e7251c312ead646c0fb0161760cbcb7d8f2c08d3967550f814688fb9  fl_driver_29201.log
  86877c2562a40f1f3139f38c2a4d36373d4726890d211080a8b9ed757b821c67  fl_driver_29231.json
  da0e41cfa359f5db5b155acbb46d96c5dec3e4d16b2c2367053514d605d7bbda  fl_driver_29231.log
  31d7e85745711bd37b5fbddead62f7af463ad233df5a6fcca7cea6acbfac9a0c  fl_driver_29303.json
  f68fe1c3dc90d239c811345939bec5d0723f0e2cbbc28dd522503b35fca7aea1  fl_driver_29303.log
  6919a20feaab00aaa330b844c1fc125c07c21a75cb22dc3580ff501b71f2edb3  fl_record_check.json
  e0f8fd9169ab92458f7c1612f8dae39a15b5b9b5cee546e15c7a8656e480ca67  fl_record_check.log
  f1368568d887ded0c1e75ffbb999552f8df97cf0299f0c36d310f70f00d1fa65  law.json
  fb47baef783595577185030b1f9ecc60147fe5aaccb52e54ff26c009b6362a36  main_100019.json
  5be57be362a2df7cae290d682af20ee67bcfe306b69396ab1c93685272df37d7  main_10007.json
  a81c9ff622030547a8574d2f0253a550df310db341e3fab4bddd0dc2499de4ab  main_1013.json
  fcae8e7f6a546037efea77982580b7ec07784651eac70486f64f2071013975bd  main_167.json
  d9bd48fc5f1f449bf2f0ae4d716d52882633effb4ab7dd27d86a45ab3089f8c7  main_20021.json
  3c122878756a67ab64514c08ae4ded8c335d561565ef49a9adaca4c88e6f3232  main_50021.json
  724650def584814845b867310716a95645513a4af4dafd2cad390c0d7d81c180  main_5003.json
  fd9e6e11e57cb5a16796f6ebaa28ed147078542ce31a1688852077851f971ea5  odd.json
  17c59f87767ab4a93d195052e1be36753fc906df0f7f1469eeec6d8bb731cbe0  rerun_compare.txt
  c3b522fe681109595906c0762ec3f0d94db9699899e4b9462bb14a507326b1e6  rerun_fl_odd_probe.txt
  f099f2e1bd3ac475ee631e96a544aa3534afcb874d808feec31d8639d11b2ad7  xi_grid_100019.json
  d456cb9f3eef39eb7fcae5f7ae6c182805602e38d2b8aaa0f8be527a4bc53a1d  xi_grid_10007.json
  1a9dedaa62664f52815cbc0eef866838712433779b570f216c5bfff1f8c86e23  xi_grid_20021.json
  c05b1679383944f68fc82fbe38ca98cf1f96ec050bde45b8e5a20438a91ebe56  xi_grid_50021.json
  0d1511d7dee777ccde4762e7c97a6fcae40a033cea00a6a34ed805ddb9737756  xi_grid_5003.json
  04e0d6fcb990ed2a0ee7816382cefa58e5233a3a995ee6f24e00fd6a09623996  xi_pairs_20.json
  e92dab79fb536140967b441b305f5ca129877b43134431d6e26d5486fe789747  xi_pairs_26.json
```

The agent's scripts, compute/sage/front_law/ (byte-identical to the scratch copies, `cmp` at packaging):
```
  569b5b670352e758e2eceea7bb8cbaec6699d9adc7a1840652029ffbc705298e  build_level.sage
  c384ecb880246043a6c934409493cb75a469b5a7f6434bce7eed0e366095f74f  fl_common.py
  7632ae8689e72b7ba4f0449388593e785920739053ccf282d46378a685f7fa91  fz_common.py
  d64e11cd1b5d7d082aa223816fd8cee7eaa99b2946978b3f9c2d41f359ef3015  fl_fix.py
  1ef732fff7e96bb6cdcd1e553a8cb80f35f496027f8784658d1cecd3b5ca5b24  fl_main.py
  e5832fe69c78a2ad584793da1fe3b672d992b1bb55c9bb6f8cb213e24f5db6ef  fl_law.py
  77eee6a40c73af7f5912f740841fca885ccfa6ea7b5a32763186a7e162dd1dc4  fl_odd_probe.py
  7e8d0d56fdbe89bcbcc376742157d530644197cea2093dd12435da1659fb9f55  fl_odd.py
  69bc305b6611b967396cb3cfc8b51632805aa59937b870525ffd7c113e368378  fl_verify.py
  babd8d48a2193e89a1160c99bdc233324a220394b182ce1ab07f39554bed3e0d  fl_leanfront.py
  1b5b721ad607b9d1d636f850aeea9c749d195bb888d7cc52842ca15c92c07639  fl_xi_common.py
  897c0b05a85877209f02a1971f339ac8799589aed1e1f27ec9aab642a24b060e  fl_xi_grid.py
  9020cd05019e6abb66b22ad2a7706a43d87809d9fc1fc99490e7f51e30412bbb  fl_lstar_line.py
  04d86e3c230b5dc2268d1cd32feb4e15c523449c00d9b7123fa3d670fd20e190  fl_xi_pairs.py
  87bbc5227ac31175655ec3b4a53d2e000921a3b143b59d3984dd028ac612290c  fl_tables.py
  321576fc067c2f6869aeb1fc67972f0d51d95b6fab0eecf1d276f2e292bd58a9  fl_try.py
  8f4b14c727e08b5dfa208a0611378efbbbcba163bd228391c120c2b833ea2224  fl_try2.py
  0a64f2d31729c6f717b22aa3f449a64fbad06a4e9615762a0e6b01b4b7e5cc01  fl_xi_speed.py
  b941d9f057c8196811f82939757f3b8b213e4eb7a9266d14f6efcd793382f1c7  peek.py
```

Written at packaging (not the agent's): `data/fl_driver_<p>.{json,log}` (the driver at 10007, the six C(p) levels, 100019), `data/fl_c_table.txt`, `data/fl_record_check.{json,log}`, `data/rerun_compare.txt`, `data/rerun_fl_odd_probe.txt`, and the code:
```
  9b55619842b74ac2851c6f586b5c48fd2bc003934280e78664cca29844032224  compute/sage/front_law.py
  ebcc8f0a200f22cd5260f8893f60a2d28b9390a096c3605ebae35692f797e900  compute/sage/front_law/fl_c_table.py
  c3ffaaa3a03d1de37e0b5a3f89b79553a18ef07df4d7eb58f2e7f1c09ccf3e9c  compute/sage/front_law/fl_record_check.py
```
The driver `compute/sage/front_law.py` carries its own edit list at the top; it calls the unchanged `fl_common.py` and `fz_common.py`. `README.md` in `compute/sage/front_law/` is written at packaging.
