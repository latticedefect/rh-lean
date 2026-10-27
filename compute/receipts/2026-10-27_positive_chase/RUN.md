# positive_chase -- 2026-10-27

## Proposal
- QUESTION: Tom, 2026-10-27: 'chas ethe positive results;; I think you're missing the headline here from the data and being too narrow'. The orchestrator's headline, written before the run: every obstruction found 2026-10-26/27 is one explicit object, the edge theta of the eta row, and with it removed positivity holds everywhere tested. Does it, under stress? (A) Brandt-free: is Q_corr = Q_level + comb_I5 (the level's window form with the ideal-count dual remainder removed) positive definite and equal to the limit-compatible Q_lim40 at 5003, 20021, 50021; (B) uniformity: Q_corr and the truncated form Q^(X) = arch_p - comb_S - log N1 A0 - I_X[G_D] (prime side, every height, no zero list) on 17 further class levels covering all 18 classes of p mod 108; (C) beyond height 40: Q^(X) for X = 2.5 ... 8; (D) larger spans; (E) controls (Davenport-Heilbronn, sensitivity to displaced zeros); (F) the far_left_zeros 50021 weight 4.5e113.
- HYPOTHESIS: Registered, two readings (proposal.md): the brief's, Q_corr = Q_lim40 to small relative error on every span at 5003, 20021, 50021 and Q_corr positive definite, at every level and class, lambda_min(Q_corr) -> lambda_min(Q_eta); Q^(X) has the same inertia as Q_lim40 (PD); the corrected form stays PD and the failing support grows with p. Mine, from the prior receipts only: (A) fails at a = L/2 at 5003 because I5 places each far-left zero only to delta ~ 1e-3 and the Weil form multiplies delta by the zero's weight (residual ~ 2a x weight x delta ~ 1e11, marginal at L/4, holding only at L/8); (B) no strong p-trend; (C) kappa(Q^(5)) = 1 at cosine L/2, X <= 3 PD; (D) Q^(X) fails at large a through the level's own strip zeros (|beta - 1/2| <= 0.216 at 5003); (E1) kappa(Q_DH) = 0, so the DH control cannot separate; (E2) the uniform displacement threshold y* <= 0.2 on the L/2 spans and > 0.5 at L/8; (F) 10^113.65 stands.
- REFUTES: Brief's (A): refuted if Res = Q_corr - Q_lim40 carries a negative square of Q_corr, or ||Res|| is comparable to ||Q_lim40||; the headline is wrong in its Brandt-free form if Q_corr is indefinite where Q_lim40 is PD. (B): refuted by any negative square of Q_corr beyond its error bar; wrong if one class has a negative square of Q_corr or Q^(3) that Q_eta does not have. (C): refuted if Q^(X) has a negative square at some X <= 3 where Q_lim40 is PD; wrong if no X > 2 makes Q^(X) PD on all spans. (E2): the headline is uninformative on a span where y* exceeds the level's displacements. (F): refuted if the two precisions or resolutions disagree by > 0.01 in log10 or differ from 113.65. This driver (cheap part): any item of its rule failing.
- NODES: RH_CMStrip_StripLevel_level_explicit_formula, RH_CMStrip_StripLevel_Qlevel_eq_zero_sum, RH_CMStrip_StripLevel_R_tendsto_zero, RH_CMStrip_norm_F_sub_L_le, RH_CMStrip_F_sub_L_eq, RH_BrandtProbe_exists_stripLevel_principal, RH_CMStrip_completed_swap

The full proposal, written before any computation (`proposal.md` written 2026-10-27 11:28:20 EDT; the first script, `pF_weight.py`, at 11:28:51, its output at 11:31:47, and `runB.sh` at 11:31:23), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, the same as the block at the top of `compute/sage/positive_chase.py`. The NODES line is new at packaging (`proposal.md` lists none): the sealed statements of the strip-level development whose objects this run measures (the level's explicit formula and the Weil sum over its zeros, the convergence of the level function to the limit, the edge identity F - L, the strip-level principal existence, the completed swap); none is analysed as a hypothesis here and none was proved or changed.
Register: `dag/plans/2026-10-26_hints_register.md` H89 (new, UNTESTED for positivity by construction), H84, H85, H87 and H88 (a line each); LIVE_PROOF.md section 0.4 item 14 (new) and items 10, 12 and 13 (a pointer each), section 0.5, section 8 2026-10-27 (second entry of the day, `positive_chase`).

## How this receipt came to be (read first)
- **Whose prediction.** The question is Tom's message (verbatim above, in `proposal.md` and in the commit subject). The headline was the orchestrator's, written before the run and recorded in `proposal.md` (l.4 - 5); the framing as ten tests (A) - (F), the pre-run estimate for (A), the two readings (the brief's and the agent's) and the refutation conditions were written by the agent in `proposal.md` before any computation. The agent's own pre-run estimate (A) held and the brief's prediction was refuted except at a = (log 46)/8; the other registered items are scored in RESULTS.md section (11) of the packaging summary and in the agent's sections (A) - (F).
- **Command lines.** The logs record no command line (no `time` was used); they are reconstructed from the `run*.sh` scripts, the file names (the json names carry p, the fractions and the abscissae), the json keys, the scripts' headers and the file times, and given in `compute/sage/positive_chase/README.md` (run order). The driver `compute/sage/positive_chase.py` is the only code written after the results.
- **Edits after runs (from the file times).** `pG_sweep.py`, `pG_sweep_lib.py` and `pD4.py` carry the file time 12:14:18, after the first outputs of `pG_sweep` (20021 at 11:59:24, 5003 at 12:04:12): the version that wrote those two is not kept (the kept one wrote the class-level groups at 12:18 - 12:19 and 50021 at 12:21:58); `pD3.py` (12:02:23) imports `pG_sweep_lib` (12:14:18), so its outputs (12:16:27) are of the kept scripts. `pB_rows.sage` (11:33:40) is later than the first `runB.sh` outputs (11:31:23 - 11:32:19, n = 12000): the first-pass logs are in `log.txt`; the kept script rebuilds the same rows (below). `ptables.py` was last written 12:27:48 (`tables.md` 12:27:49). No other kept script has a file time later than the first run that used it. `l5core.py` and `fl_core.py` were copied into the scratch folder (11:33:15, 11:50:23) and are not edited (`cmp` against `compute/sage/link5/l5core.py` and `compute/sage/far_left_zeros/fl_core.py`).
- **Bugs and repairs.** (1) The retraction: the first-pass Q^(X) values at 20021 and 50021 for a ≥ 2.87 (cosine −0.057, −0.18; `pC`, cached rows to 34275 and 214419) were row-end tail artefacts; the extended rows (`ext20021`, `ext50021`) and the half-row check (`pD3`, `pD4`, `pD5`, `pG_sweep`) removed them. `tables.md` T-C / T-D keeps the old values marked SUPERSEDED (tail) and T-D2 has the reruns. At 20021 and 50021 a = 3.83 remains row-length dependent (undecided). (2) The registered X = 2.5 and 3 were first run at X ≥ 3.5 (cached rows do not converge at small X) and then on extended rows. (3) The agent's `(B)` Q^(X) at the class levels uses the 200000-row extension; the binned Q_level and Q_corr use the n = 12000 rows (the binned form needs dual terms n < N₀N ≤ 2162 only).
- **Rerun at packaging** (from the repository root, `sage -python`, Sage 10.9). (1) `PC_OUT=compute/receipts/2026-10-27_positive_chase/data/rerun_driver PC_WORK=<scratch> nice -n 5 sage -python compute/sage/positive_chase.py` (512 s at load 4 - 7): the rule (7 items) prints `CHEAP PART ... hold`: the row gates at 1571 and 5003 (theta functional-equation defect 1.5e-15 and 6.9e-16 for the chosen cell, 1.73 and 0.98 for the others; I5 mismatches 0 against 10 and 30), the rebuilt 5003 / 20021 / 50021 rows equal to the cached rows bit for bit on n = 1 .. 7560 / 34275 / 214419, Q^(2.5) at 5003 on the four own spans positive definite with the ratios 1.051, 1.050 (L/2) and 0.994, 0.992 (L/4) and half-row changes ≤ 1.6e-8, λ_min = 3.1639e-4 (cosine L/2, registered 3.164e-4), X = 4 on that span −55.129, and at 1571 (own L/2, cosine) Q^(2.5) 0.1184 (ratio 1.087) against Q^(3) −0.1502. (2) The agent's row builder `pB_rows.sage` rerun in a work folder for the 17 class levels (n = 200000, 167 at 12000), 20021 (150000) and 50021 (600000): the 20 `.npz` files are **byte-identical** (sha256) to the agent's; `l5_extend_rows.sage` of link5 (5003 to 20000 and 410000) regenerates `rows_ext_5003_20000.npz` and `rows_ext_5003_410000.npz` byte-identical to link5's (sha256 in the link5 receipt). (3) The kept `pG_sweep.py` at 5003 (rows to 410000, 5 min 43 s) and 20021 (to 150000, 1 min 38 s): all 16 entries have identical κ, unresolved count and row length, and λ_min, half-row λ_min and Q_η's λ_min equal to the last digit (the earlier version of the script that wrote the kept files, not kept, gave the same numbers); `pF_weight.py` (1 min 54 s): the four runs equal the kept ones, log10 113.654503; `pD5.py` (1 min): identical; `pcheck_mp.py` (25 s): ĝ 7.2e-14 and the three large levels as kept, but 2.1e-11, 1.0e-11, 1.7e-11, 1.5e-12 at 1013, 1049, 1187, 1889 where the kept json has 1.5e-14, 4.7e-15, 1.2e-14, 6.4e-15: the kept json was written with the class levels' n = 12000 rows then in place, the rerun has the n = 200000 rows now in place, and the 1e-11 is the truncation of the series at an absolute 1e-12 in `pcore.G_line` (eps = 1e-14 gives 1.3e-14 at 1013). All in `data/rerun_packaging.txt` and `data/rerun_packaging/`. Not rerun: the binned evaluations (`runA.sh`, `runBf.sh`, 77 runs of 2 - 3 min), `pA_assemble.py` / `pB_assemble.py` (they read them), `pC.py`, `pD3.py`, `pD4.py`, `pX_scan.py`, `pX_zeros.py`, `pE_controls.py`, `pE2b.py`, `ptest.py` (needs link5's `weil_5003.npz`, a 7.5 min script of link5) and `ptables.py`; the agent's `tables.md` is kept as it was.
- **Inputs read from outside this repository.** `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532), `rows_20021.npz` (d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad), `rows_50021.npz` (6ee88cc2cacf2fc2893118e34a0b02c799c8b5ea83839d0cdae7f1bf84b01e74), read-only, in place (the cached rows; also the scripts' `NPROWS` and `BR`); nothing from new-physics is copied into this repository. In this repository (committed): `intake/raw/research/sage_2026-10-24/{forward_zeros/zeros_5003.json, zeros_20021.json, zeros_50021.json, joint_weil/lfun_zeros.json}`; `compute/receipts/2026-10-25_dual_remainder/{farzeros_5003_all.json, forms_5003_19.json}`; `compute/receipts/2026-10-25_dh_control/zeros_DH.json`; `compute/receipts/2026-10-27_link5/data/forms_*_frac*.json` (link5's binned Q_level at the three levels, read by `pA_assemble.py`); `compute/receipts/2026-10-26_far_left_zeros/` (the 50021 weight's definition, `fl_weights_mp.py`'s, restated in `pF_weight.py`); the link5 scripts (`l5core.py`, `l5_extend_rows.sage`, `l5_weil.py`).
- **Lean read.** No Lean was read, written or run; `lake build` not run.

## Run
- levels and spans: the 17 class levels p = 1013, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1571, 1889 (p mod 108 = 41, 47, 77, 89, 11, 17, 23, 29, 71, 83, 101, 107, 5, 95, 65, 59, 53; class 59 is p = 1571; 167 has N = 1 and no window, built for the record) plus 5003 (N = 46, N₀ = 47, H = 418, class 35), 20021 (N₀ = 186, class 41) and 50021 (N₀ = 464, class 17), 18 classes in all. Spans: cosine 16 (cos(2πkw/2a)β_a, k = 0 … 15) and thesis 6, support |w| < a, as link5's `l5core.py`; supports a = (log 46)/8, /4, /2 (fixed, 5003's own), the level's own (log N)/2, (log N)/4, and larger fixed supports a = (log 46)/2 × {1.1, 1.2, 1.25, 1.3, 1.4, 1.5, 1.7, 2, 3} (3.83 = a = log 46; up to 5.74 at 5003); the abscissa X = 2.5, 3, 3.5, 4, 5, 6, 8.
- rows: the η row S and the Fricke-dual row D from the CM(−108) Hom-lattice thetas (quaternion arithmetic, no Brandt matrix) to n = 200000 (class levels), 150000 (20021), 600000 (50021) and, from link5, 410000 (5003); the fixed cell of W chosen by the I5 law D(n) = 2r_K(108n − p) (0 mismatches) and checked by the theta functional equation; gate S = 6a_η below N₀.
- method: (A) binned arb formal log (`dr_forms_i5.py` / `dr_forms_lv.py`: link5's `dr_forms_frac.py` plus an I5 switch and a rows loader; PREC 400; error bar = the shift between the two finest binnings) for Q_level and comb_I5; (B) – (D) the new FFT contour engine `pcore.py` for Q^(X) (checked against link5's Q_level at 5003: with the 34 far zeros added back it reproduces Q_level to 6e−12 at a = L/4 and 6e−5 on entries of size 1e13 at a = L/2, eigenvalues to 6 digits, halving the τ-step changes nothing); the tolerance for a resolved eigenvalue is the larger of 10 × the binning shift (or half-row shift) and 10 × the float floor; (E), (F) as the scripts.
- precision: float64 numpy for `pcore.py`; floats against mpmath, as kept in `pcheck_mp.log`: G(3.5 + 39.07i) to ≤ 4e−14 relative at 7 levels (5003, 20021, 50021, 1013, 1049, 1187, 1889; the class levels with their n = 12000 rows then in place; with the n = 200000 rows the rerun gives up to 2.1e−11, the series truncation at an absolute 1e−12) and ĝ at a band zero to 7.2e−14; the binned route in arb at 400 bits; the 50021 weight in mpmath at dps 60 and 120.
- versions: the logs show none; at packaging SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, mpmath 1.4.1 (`sage -python`); that the agent's run used these is an assumption, supported by the packaging reruns equalling its rows byte for byte.
- machine: Apple M5 Pro, 15 cores, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; shared).
- wall time: 60 min from `proposal.md` (11:28) to `RESULTS.md` (12:28) on the file times (the agent's own count: run 11:30 – 12:30 EDT, nice 10, load 7 – 16). The driver: 512 s; the packaging reruns of the row builder about 4 min; of the sweeps and checks about 10 min of CPU in the background.
- repo commit at packaging: 44f8603 (branch exp/positive-chase, cut from main 44f8603; the commit that adds this folder follows it). The run itself used no code of this repository except link5's `l5core.py` (copied unchanged) and far_left_zeros' `fl_core.py` (copied unchanged).
- log: `log.txt` (every non-empty log of the agent concatenated unchanged, in file-time order, with headers; 146 logs).
- **Repairs and departures:** (1) the retraction of the first-pass tail artefacts at 20021 and 50021 (above); (2) the extension of the registered X = 2.5, 3 runs to extended rows (above); (3) the E2 extension (single-zero thresholds, the level's own displaced zero one at a time) and the whole post-hoc section (the third family of zeros, zero removal creating negativity, I5 over-correcting) are labelled so in the report and were not registered; (4) the driver's tolerance for the theta functional-equation defect is 2e-15, not the 9e-16 the report states: the defects of the chosen cell run 2.1e-16 … 1.9e-15 in the kept logs and json (largest: 1.9e-15 at 1181, n = 200000; 1.65e-15 at 1181, n = 12000; 1.74e-15 at 50021), i.e. the rounding of a float sum; the report is kept unchanged (RESULTS.md, packaging notes); (5) the report says the wrong fixed cell fails "by O(1)": that holds at the class levels (1.73) and at 5003 (0.98); at 20021 and 50021 the other cells' defects are 2.6e-2 and 2.7e-4 (not O(1)), and the I5 law (114 of 185 and 274 of 463 mismatches against 0) is what decides there. (6) the report's "floats against mpmath ≤ 7e−14 at 7 levels" holds of the kept `pcheck_mp.json` (class levels with n = 12000 rows); with the n = 200000 rows the same check gives up to 2.1e−11 at the class levels, from the series truncation at an absolute 1e−12 (RESULTS.md, packaging notes; `data/rerun_packaging.txt`).

## What was NOT done
- **No completeness certificate for the band zeros.** The shallow zeros of Λ_S at Re s ≈ −1 … −2.3 were located in four boxes only (1091, 1571, 5003 twice) and not searched elsewhere; the positive statement does not need a list (Q^(X) is zero-list free).
- **Class-level (A) is binned only** (2^14 / 2^15; errors ≤ 0.1 except 1163, where the error is 1e3 on −9.2e7); no contour-shift cross-check was run there. At 5003 the independent contour shift agrees (link5).
- **The cosine span at large a** (a ≥ 3) is ill-conditioned (Q_η's λ_min ~ 1e−13): verdicts there rest on the thesis span and on resolved negatives.
- **a = 3.83 at 20021 and 50021 is undecided**: the dual row has not converged in length (half-row checks); rows to about 1e6 – 1e7 would be needed.
- **The band zeros as a Φ + E₊ balance** (`w_in_strip`'s test) and their closeness to L(η) ordinates (noticed post hoc: three of four within 0.04 – 0.11) were not tested.
- **No random photon-free-row control**: its window positivity would only repeat (E2), which showed the spans' blindness directly. Q_DH on our spans is on the zero side, heights ≤ 130.
- **No Lean was written or run.** The three Lean candidates in RESULTS.md and in LIVE_PROOF §0.4 item 14 and §8 are the agent's text, not compiled.
- Not rerun at packaging: see "Rerun at packaging".

## Files
All files kept in git are under 2 MB (the largest, the nine `forms_i5_*.json` of the three large levels, are 1.21 MB). **Nothing in this receipt is a `.npz`.** Left out of git, sha256 of the agent's (the 39 rows files `rows_<p>.npz`, `rows_<p>_n12000.npz`, `rows_1571_full.npz` and the two in `ext20021/`, `ext50021/`; names are the scratch folder's; the 20 files that the packaging rebuild checked, and the two 5003 extensions of link5, were regenerated byte-identically; `rows_<p>_n12000.npz` are the first-pass rows, copies of the rows before `runRext.sh`):
```
  367463c46c8c3b3b1f6cafd83a988c6ed2f40f67c588bfd492f195bdceb043e7  rows_1013.npz  (767302 bytes)
  ab6f1b6a4a4941df91b1cc6529991dc8bf61ed7e0aae545a98c01f10a5dcd1a7  rows_1013_n12000.npz  (39640 bytes)
  c6742a9e848911ff1206f767787c7f45b2cac5961049efb092f510e514275bcb  rows_1019.npz  (764242 bytes)
  cdfe2903c323bf617ddb0bf4b48597b9b5e026ced5a3430482d73c035c1d98c5  rows_1019_n12000.npz  (39403 bytes)
  8e0f3a4209313235fc49d667dde710b260d5316e99b67bfa90a526e6a47b17b8  rows_1049.npz  (761119 bytes)
  8454dda9cef7f1f492ae5f6d39f7608e62c985661b06d7f2b18cb7d68c7ddff6  rows_1049_n12000.npz  (39033 bytes)
  1d3d61e3b3837cca784360c78dbb12a10037488d09e54fd86993ba88cea3c89c  rows_1061.npz  (763825 bytes)
  201094394822ce9b752d744974a865ff8dccd66ff03c95e585e9a2cad9c1a61a  rows_1061_n12000.npz  (39413 bytes)
  c35c289caa1829c10ea97a2efae3f056bf6cfef72542cacda60d173056e4938f  rows_1091.npz  (761717 bytes)
  f71891c06473314c91f9eabe2d94af5d50568f066af04553be3cb4cfa404db83  rows_1091_n12000.npz  (39218 bytes)
  e57bcd22606fe70a5a3a959d7711c62f6a2343c58f76e577fe41b6bedbce32b9  rows_1097.npz  (760579 bytes)
  462ff4e967298090de8a4abc5d7afb6c98c10b4c77c46656c93790029506a803  rows_1097_n12000.npz  (38936 bytes)
  ad691093924e61c7dce5b8cc01b4a272a7619996a5eeb247ed7e19170c561989  rows_1103.npz  (765519 bytes)
  08bdef238d266c18dc1a304643af1f05275e6020d9c67c8fc133436e6d65ac18  rows_1103_n12000.npz  (39381 bytes)
  6cdfa9d0f5c751c93335447a6ecf46d959fd80ff5a86d6f13c623fda671ebe1f  rows_1109.npz  (760909 bytes)
  973374201442e8f4c2a1ec25f02affcf0b4eb32d1b2d6db3475433d2e04a53fe  rows_1109_n12000.npz  (39021 bytes)
  ab380693d67601dea7456fd4b2df1bc36cf9d0d93492a91146a50480cf487765  rows_1151.npz  (760391 bytes)
  e9d1b95887c8ac4d1d1365719c4f748d9166300303c369f38aea17eddd3fb029  rows_1151_n12000.npz  (38974 bytes)
  df6626d0b889a8a2badc4a29050cabb16e12ec03b6d2c58d78ca98e269737ee1  rows_1163.npz  (762042 bytes)
  2932b0ea4d975f7bbcd3654f6a23c2b2f87fb8ac94ea8049f9473583771327ba  rows_1163_n12000.npz  (39186 bytes)
  f733ea5bfea049c2f0d81b17bd48de28619db3f642c7a41ea580667d5f71de68  rows_1181.npz  (756298 bytes)
  dc158d0b97366f40e903c06a7e75419f7bf889010a093404f979c53b5e6b176e  rows_1181_n12000.npz  (38654 bytes)
  906cf17f60f670515a3e0de9beaa765e15e74607567a43cdb7bb0039d8aa18e6  rows_1187.npz  (760741 bytes)
  ed013f3e65b6b5daa9059b8439df61cdcc7eabed7b570fc2ef78e1d2c95e8c96  rows_1187_n12000.npz  (39091 bytes)
  d946595afa32b314a8f320feed05e5d268fb006d36413d14936cc98af11a245a  rows_1193.npz  (759936 bytes)
  448cbe1a18410b3c1eb926c6fd488b9250f947b1e8e2a766cc653d56c98139ab  rows_1193_n12000.npz  (38914 bytes)
  e80fed7c6b41d83042e9dec630d978d22b30b92e1ba2cbabf04414627ff2290c  rows_1283.npz  (755706 bytes)
  7a50f6186c92474ceb6bd3fa3d008eb5e90af51991fe532498aec23c638928ce  rows_1283_n12000.npz  (38590 bytes)
  b1df9e435dc0682df077ad66caf2616cc34ae4dd463daefd2b65d3ae07c93ca6  rows_1361.npz  (750587 bytes)
  810b48978f2dfbf68a775beb14096fc9a17c62cda9194e7a95fb88739c0c5d74  rows_1361_n12000.npz  (37979 bytes)
  4c712e0b56cc6033206c03d6ac5032d35bd50e098806fe40f488b57e0cfba800  rows_1571.npz  (746698 bytes)
  4c712e0b56cc6033206c03d6ac5032d35bd50e098806fe40f488b57e0cfba800  rows_1571_full.npz  (746698 bytes)
  5a9a0814ccf5827e7921655e292e759b0ed1d3c2585d7dc1b3e89c47b2e4c416  rows_1571_n12000.npz  (37643 bytes)
  20c0053f04406b56562d862412b3d22fcf3852d0831886a29aa3144ff0a77dbb  rows_167.npz  (45004 bytes)
  68b6db5dd2d69ea8709b4785e35d7c872193552035bc20f265da4650616f1d84  rows_1889.npz  (744531 bytes)
  1a44bd2cd0b213fd9141a411c78f57d389c202bb00d5db985a6fed959b96c2ca  rows_1889_n12000.npz  (37299 bytes)
  82d9f1fbc10ba937b0a22819e7e219183ac69fd65c8cda88790685b7bdd1c628  rows_5003.npz  (20111 bytes)
  3e9c1bb15b153a7e16830acb7bdb6c5e2b63302d3e6f26c29277765e02712fa1  ext20021/rows_20021.npz  (439887 bytes)
  668c73a00f05644785586d3284b4283bd1290f54a28795aa67b4a28f697e4c43  ext50021/rows_50021.npz  (1842052 bytes)
```

Left out of git, sha256 of the agent's (the 68 binned class-level forms, 0.95 MB each, 400-bit decimal strings; regenerable by `runBf.sh`, not regenerated at packaging; their eigenvalue data are in `data/pB_assemble.json` and `tables.md` T-B):
```
  667cb437ea267a2a64b46d7dffe260ee451c0087e535838a9bda90a492ede311  forms_1013_15_frac0.5.json  (955844 bytes)
  2526c3ad7d7a80b2541334cd27ce3de7b3e18805cfe606e615517e6659c3871a  forms_1013_15_frac1.json  (953778 bytes)
  e105faa5386d4c9c3c9eabf26f44b7cc7eed46bbe1567b868ae2400da47096ec  forms_1019_15_frac0.5.json  (955847 bytes)
  b785fefd6bfbedeae46a413f31cea722d1380c87295810bb596c0b281f7ee0b6  forms_1019_15_frac1.json  (953960 bytes)
  318aabe396a7bfed8255c29c13d3bc071777c06887b1f9123cd815de5d7874a0  forms_1049_15_frac0.5.json  (955739 bytes)
  4b6a625a11bfab65cd1d1135d4e2d499f548788b02efaddb7eedf19175da4ce9  forms_1049_15_frac1.json  (953629 bytes)
  f8635ae3f410d0fe0687747ff36a7facd1600498bcfb671cd96f59c6fdc6b7e4  forms_1061_15_frac0.5.json  (955666 bytes)
  6608ebc66cd63c0397eb68cc864b480fa788a27f77b197ace1d5fc469bd8f381  forms_1061_15_frac1.json  (953308 bytes)
  c9a2bba82bf692908a1eb87750f73b8115a5901a999a78ecc721aca48592664e  forms_1091_15_frac0.5.json  (955495 bytes)
  f376d06797b63558c945468ffb5b8b7957588b9216bb92dbbc2c856152485f3a  forms_1091_15_frac1.json  (953523 bytes)
  cb669dc5c9c3940db17e7c5591744bf5a9b3567d9f460cec7e80c00cd1b443b1  forms_1097_15_frac0.5.json  (955956 bytes)
  b836f2fc3c26130ff9f9a35cf3032806b0538cf4b956fdc4b1159e84c7059ba0  forms_1097_15_frac1.json  (954163 bytes)
  63680b6b4bc49d5e28dac848aded881346b2de86ffd6e9f25e1d61a553e052e6  forms_1103_15_frac0.5.json  (955593 bytes)
  c891ab1f8cbe6cc2dee630bf7430091041e3aee59bc9a1009c94f6cffb9b86af  forms_1103_15_frac1.json  (953328 bytes)
  6db6b6ff6e009a4b37a6e1fc49ade44a746e947385417836ba5005a37637294f  forms_1109_15_frac0.5.json  (955516 bytes)
  2c28bd4a8ed50f0e46bbb5e4167ad4a7910e07a1c61002d2982e1bed2f9ac4f7  forms_1109_15_frac1.json  (952840 bytes)
  a59d87c13c928c6389901333c58aa7b34ff6c172ee4422681d62bc58e64737dd  forms_1151_15_frac0.5.json  (955538 bytes)
  216a134284db22a525839071004c85894fa438ef97ecbb5c86293dc32307d320  forms_1151_15_frac1.json  (953269 bytes)
  4b563e020162eab0abffdfb7a4dee57355a597dfdf9379f6cf3f8e4998665d61  forms_1163_15_frac0.5.json  (954676 bytes)
  af73d0468c3e44c5b58097e34daccbf737954ea6535108f900ed3448c0c3333c  forms_1163_15_frac1.json  (954061 bytes)
  966000b1e3b4083d21d54415c1f376e1ab1eecd4eeefad0b396d145aa37761ca  forms_1181_15_frac0.5.json  (955626 bytes)
  98997940b3d427da030a336bbf103d8df8ae8803ff8cfc5fa947e9b5944ad99a  forms_1181_15_frac1.json  (953612 bytes)
  1cd738db04405d67f1649fb128c25fdfcd37ef4d18ec2c1b5c1d0597157ddcea  forms_1187_15_frac0.5.json  (955256 bytes)
  89475307c679e669bab770f4b55ada4e2c40f01e415fe0d84bd205c66b7391d5  forms_1187_15_frac1.json  (953220 bytes)
  2e9f13ee4a82931931310b5054c9d14b6ed912224fab563a182847c7c994a592  forms_1193_15_frac0.5.json  (955476 bytes)
  a89a14364402986453e3bb4593f5999c54b3343933ba18a06bcdda0fa1d939db  forms_1193_15_frac1.json  (953156 bytes)
  c4e8a20c0daa3f11cd7a19d8c0a3f67837bf6259526b7d926bd319c87585bc62  forms_1283_15_frac0.5.json  (955893 bytes)
  026ae74d73372cb190a53fe5ac781f9714ec2a238560417c58e22605a246f4da  forms_1283_15_frac1.json  (953858 bytes)
  f6d18f6f44afa20ccabfcc3a2fbb2937a10c5d5a4f3c2ef63f6694bef31710f1  forms_1361_15_frac0.5.json  (955690 bytes)
  4b12397ebe37c61d9648aa4efac2726c35fd84721d6e70e4d5bf47316d6dc4ef  forms_1361_15_frac1.json  (953219 bytes)
  954938e9aafb6ec2810914f6c88c0399ea7aa2564ce2ee41a579e565e10e9eea  forms_1571_15_frac0.5.json  (955661 bytes)
  e655169c1a2b10feaa5273e13546dadb4c15642a125627243a4b6b76e90a0d3c  forms_1571_15_frac1.json  (953647 bytes)
  945cc070ea1a4427e91674e3fc666dd79c630e309479f3f7c14cc31e7d0e2e8d  forms_1889_15_frac0.5.json  (955444 bytes)
  e5013df65c697a65ad6480aec6838397e5bb3d7aa5e12988c75b45672c6955ab  forms_1889_15_frac1.json  (952918 bytes)
  aa9d05eba93fe34eb2ef3c23d8cc265b9e01ad2537240362087afd23ec31b476  forms_i5_1013_15_frac0.5.json  (955835 bytes)
  c82806fc8b2764a9630b5aa3eb21925491a4f2194acb7fc48a2a6f4e2315992f  forms_i5_1013_15_frac1.json  (953796 bytes)
  c8b7a6db297673b34f3fbf12680f6dccab0fedc9f4f278e6028d045034da627a  forms_i5_1019_15_frac0.5.json  (955939 bytes)
  2e7ff87b63f8fe51d0bc980b8a14c9bd750b752932a89726791cd5b092f180bd  forms_i5_1019_15_frac1.json  (954085 bytes)
  ba5e8b677c1c63303ed64c0b83ff5e942f0f877a2405e7c8cdb4c52290fac18e  forms_i5_1049_15_frac0.5.json  (955729 bytes)
  6c8d7d8caddb339fe783f873974013c211d5133a0b09ab31a60a40d4fb5d9f83  forms_i5_1049_15_frac1.json  (953622 bytes)
  4f64cea9b8f15e76000599e25cef7ed1560c8124eae7c015c73631d194aace95  forms_i5_1061_15_frac0.5.json  (955643 bytes)
  126db974adef6a58f33aaf1d38284020fe95747f127f25ff100e614b6ee8ba47  forms_i5_1061_15_frac1.json  (953220 bytes)
  f99635e1dbe77b50727aae377ccb465c7ce51f020d56a1f466dcd25c7054bacf  forms_i5_1091_15_frac0.5.json  (955522 bytes)
  f59491428efb5e1d3d725085bb4633d82179e48b1310e85f12bd286b02f1e337  forms_i5_1091_15_frac1.json  (953587 bytes)
  45f06477d02598215a22dba00e5e4394d3f2b5ed9de31c6d29c73f4d226ce7ab  forms_i5_1097_15_frac0.5.json  (956035 bytes)
  9ce0625b22197782517cc5fbc626374c3009fbfe438805b1da2649e872a368e7  forms_i5_1097_15_frac1.json  (954419 bytes)
  f30b4c49ebd997651d98eef6c024b510bd46914b7eb9683512252ae03f5ab829  forms_i5_1103_15_frac0.5.json  (955620 bytes)
  bf245aad9fb57b1549d39420a8b537c0b1d0f0426173740dbfa4efaf3bacda92  forms_i5_1103_15_frac1.json  (953365 bytes)
  8678c9c95bb27f444a80eb2b1b775c3d146832f1afd0c1d43dc8152e2f8e8459  forms_i5_1109_15_frac0.5.json  (955527 bytes)
  a935edb749b905db80a63efa650791014e449fe180228f25aa0a7169a1b1beae  forms_i5_1109_15_frac1.json  (952700 bytes)
  f71b5e5b1779c83932352b239e160ce0cbc5047043a9cfcca2f5fc40f039a00d  forms_i5_1151_15_frac0.5.json  (955547 bytes)
  c98f417d73c0b5d94276f059c1789b22bfe2b00c7e65bb4a17c41059d12d24de  forms_i5_1151_15_frac1.json  (953089 bytes)
  0b0fc597e515f1f235b8f78b7181617c4a4ab69c0c2012cb4fea38aa970862ed  forms_i5_1163_15_frac0.5.json  (954678 bytes)
  ca067fa48f2a282887fa9a759e5f1e739f7d73e1de1b9b4ecd4db9af4b8e9ca4  forms_i5_1163_15_frac1.json  (954051 bytes)
  0e3155265d81448cbd094df6201f15f88d64a667530a5e7329ec397c765951a1  forms_i5_1181_15_frac0.5.json  (955681 bytes)
  ed4dbc2a2895773d5142c4a67e66e7a3eadc861f5f8a2263b31d3e4b8cc76422  forms_i5_1181_15_frac1.json  (953697 bytes)
  3a3494cde28fd3bcb10b5438e545869f32d41c8daf6e49526a54fe7d28584de3  forms_i5_1187_15_frac0.5.json  (955259 bytes)
  4d8badaacc789dc107251a9ff425fcd3287f421c0d26caea14acf4e810119075  forms_i5_1187_15_frac1.json  (953240 bytes)
  1a0561c836078cb869c92eac952fb4a9c7212f3269dd480c98626d2099987a91  forms_i5_1193_15_frac0.5.json  (955466 bytes)
  41f76bfb8b755464b9efae16f6bac9d5539a3ae046c9fb50444216b879cff754  forms_i5_1193_15_frac1.json  (953176 bytes)
  d502b6a0a72b1d0dbc82e14348e50f7a91af81f7d5154276a33bbcebdb3d2b38  forms_i5_1283_15_frac0.5.json  (955926 bytes)
  4ed7d1ca5f86f31ed60766791563a96965c276bac760e159cfa5897ffe930e85  forms_i5_1283_15_frac1.json  (953871 bytes)
  a3f153e6ae80dd13afacd49786bac08a43705fc0ed3e66b5eddae78c8588212a  forms_i5_1361_15_frac0.5.json  (955677 bytes)
  4e9e41f463b7c45cb85e9ba8ab5521e9cf5b649f100ebeea5cfa4a87f2763f2e  forms_i5_1361_15_frac1.json  (953256 bytes)
  c8797dbd8d1a49d5405a6931c7738922bb5ffbde76fe8a17fd7299703c3315c6  forms_i5_1571_15_frac0.5.json  (955616 bytes)
  8f6f27fb8f0a110d7c04a60f9c8e4cac1a96f9693f647e2761153b207be32a97  forms_i5_1571_15_frac1.json  (953606 bytes)
  82a09a676ad8860c5c202ea6743f7e3b46333923d4c9e12ac8bc88bfb105f2a0  forms_i5_1889_15_frac0.5.json  (955493 bytes)
  bcf4b9e6552eeda31878caca26eae24df78bdb787ab3c3a0044dee2d81980c9f  forms_i5_1889_15_frac1.json  (952948 bytes)
```
In git, folder files and data/ (sha256, taken at packaging; RUN.md itself is not listed):
```
  7a145bf37703345cfbf6ffbba76ea1766e5f3412985716bb343224d7df3c6c13  RESULTS.md
  96dd96d41b22358f8f8e98fa03dec90e07d598bbc8053e267b7dfef771b5ce43  data/ext20021/rows_20021.json
  9bdfb8ebaf6edc556b56e4f2df7dc272cdef690583f90d7785923ce555ee829c  data/ext50021/rows_50021.json
  40c95eff229bd1e0242fdae072e742a88033d45f3a26969b5f631ec146480a80  data/forms_i5_20021_17_frac0.18335155326464989.json
  523e7c454306e7b8e9be30e1da91d59ccda0cc14ea22a59c3d94ca3e275febb5  data/forms_i5_20021_18_frac0.36670310652929977.json
  378d6c028acef7434a0e08ae81a185d477e4b9752e4a24340dede4c4e4184d83  data/forms_i5_20021_18_frac0.7334062130585995.json
  48c66aec07de89dae945db9dd9108fcdacb6798314afde4ddc89fa859b90a973  data/forms_i5_50021_17_frac0.155947037182932.json
  172a882d29e668f4293b98a332f4691f40a813fb678a8ae10cbdce95be7f4623  data/forms_i5_50021_18_frac0.311894074365864.json
  48faf3669757b0366cd3d8806c4482135c17dc80e3ca73b6baf6c08b12d2c150  data/forms_i5_50021_18_frac0.623788148731728.json
  b6191bbf43f213488c974739b6a55af4814ed5e224909baca5a97bcf72b6496a  data/forms_i5_5003_17_frac0.25.json
  50bbf7233028c58191d43326ff4e4fb34c767170d25fe6abc7ebee2949910671  data/forms_i5_5003_18_frac0.5.json
  e53398b0db1ae65cb82924962f57ad852e1c33b4be81e4b3e65ba71cdc561acc  data/forms_i5_5003_19_frac1.json
  58f18ec6e1daf8673bebe2d254dab5dccc4ccdb361c5dfa891ad0b5deb244fe1  data/pA_assemble.json
  c7a81465581e710020f1315a588266e5c308cf7d79e58e25cf16dd460808d49d  data/pB_assemble.json
  04e5d84de7fc14823a7397bd78f2e33e53763aa3857a7598fbc9b23a84792a39  data/pC_20021_0.25_0.5_1_3.5_4_5_6_8.json
  7f1bd8089266b6393dab5535377e7e71b455daaa62b71006bbda0b086118fa5f  data/pC_20021_1.1_1.2_1.3_1.4_1.7_3.5.json
  8e1d8cef93ff94155eca92c756b843dc0727f48078e457b625b8c17d4b71c649  data/pC_20021_1.25_1.5_2_3.5.json
  8dcc0fcd114efd2859c4c871c155df6f681dfe9a77e0971a6f80f869a750eb7f  data/pC_50021_0.25_0.5_1_3.5_4_5_6_8.json
  e97e43c6ff809f1ddce50501e8226135b7e2af4b5629c49e738091b95d22f748  data/pC_50021_1.1_1.2_1.3_1.4_1.7_3.5.json
  785c7f9816627afa93ca0e67debd1ac68ab183bee00c9313e86a7c0ba2e4d2c9  data/pC_50021_1.25_1.5_2_3.5.json
  36725c3d57389666fe27c2bd08a06b561f73abada2253abcae4561888708b106  data/pC_5003_0.25_0.5_1_3.5_4_5_6_8.json
  af0b72661397f0218d8d1e443737b5b49c93fba077b0ed4fc72254160a87d06b  data/pC_5003_1.1_1.2_1.3_1.4_1.7_3.5.json
  b77e7544c60c22f6c73327a67c8dca054bc4c0c880aba7eaf6f665779991cf8b  data/pC_5003_1.5_2_3_3.5_4_5.json
  7038ae53dbaae26da15aa6b17d33fb1e72a0b1813be72566d7995aab10ddf0f5  data/pD3.json
  58a9a61608faaea3f920baa77111efe27ff04ad3e07df57ee58521d8a92aaa97  data/pD4.json
  a6d84967e06e2f606b4b2227358f00308096807964f1719ea4e8da747400f548  data/pD5.json
  77b4bef335f31cc61f98c640321a2ee4514925c0f9c671aae21b5b0876dcfa63  data/pE2b.json
  6b416c3e062638dddcdcd67944831b0d768cd3e8bd2c1eab72b6706eed9266fb  data/pE_controls.json
  ed78a706cdeca237a3c00f180d2e466eb88c5798aa1ede0bb3095b2b4d550e4c  data/pF_weight.json
  23fc1197b7567fbe48b80e7c6e2828d14eaf5f6cfa3620ec1313492bee33c65a  data/pG_sweep_1013_1019_1049_1061.json
  09ed0601fb278dd59a5dad45504de108099291965f54196dfe19f417bb2d2b3b  data/pG_sweep_1091_1097_1103_1109.json
  fe41682197658c2ccc165e336fa2056e87451d25e055f46c0890544b65ab07bb  data/pG_sweep_1151_1163_1181_1187.json
  6b46130024863df22bf22c423017989ff68990022fa6e6f7cbc97c8424369228  data/pG_sweep_1193_1283_1361_1571_1889.json
  bc9ec2bb3a7b7e6ace69af4ab61df27d331a1518fa76c2cb31691069c801742a  data/pG_sweep_20021.json
  7b8d37fe1ad435f04788f0f02fb09306066bb4d37aa2f622e959a78002687649  data/pG_sweep_50021.json
  157675bfee445e7895f8158e9fd23f52397d8862ddd76fb4876b3315aeed6d40  data/pG_sweep_5003.json
  c47b0b6cad84e2c03acfc66d0d5730e696f383f639e317a9299f3fe4ac994ae5  data/pX_scan_1091_1.json
  cb259c3ad7d3d4a707d257b7d4eb1b1e9af4de237e6cb2992cadedce31473272  data/pX_scan_1571_1.json
  693e2abefd5bb6cbf66345f256bc873e51c7cc069058747eda69afa43a3037f9  data/pX_scan_5003_0.5.json
  ddb20844bd79f3bca5ee0231e41109420fdb6c275b0f86ed68e288d09858100e  data/pX_scan_5003_1.json
  1e10848cfe1955a9b4a8c756b5160dec74bb7295b91bb0e58594d491be7c4c4b  data/pX_zeros_1091_1_3.2_3.55.json
  aef1d4a32a8fd9a9fbbb0d05e7869fdcaaf0209ffa850f1c4fabdfaa53698659  data/pX_zeros_1571_1_2.75_3.json
  3a59418759678af3e529c6fa36b41eeae0c3c0fc187274dc641014017b53742c  data/pX_zeros_5003_0.5_4.2_4.3.json
  eb1cc7bcc568b2935348433b84a5e935da60b93db13c996f486001c7dc0e9471  data/pX_zeros_5003_1_3.5_4.json
  dc4dee8812d270c0cb6175f5113674b1445d129384edd311f9ec10a21819613a  data/pcheck_mp.json
  a49a2cfa875c3ae659c67626bae78ed41802765c1c0a94a528e9a23d2da267c1  data/rerun_driver/positive_chase_driver.log
  e06e8b84958a835a32388f63b5f57e486500b633ffa1c6f9e7b357e06cc95133  data/rerun_driver/positive_chase_rule.json
  25d4e196590c359aec3b64a448b497ff5696fa70e2a44df83f49e91be9c5b7f7  data/rerun_packaging.txt
  a6d84967e06e2f606b4b2227358f00308096807964f1719ea4e8da747400f548  data/rerun_packaging/pD5.json
  b20fc90b99a7b1aa9ec27307313eddde0093c7a30e4497509df7f12eecb7fa3f  data/rerun_packaging/pF_weight.json
  bc9ec2bb3a7b7e6ace69af4ab61df27d331a1518fa76c2cb31691069c801742a  data/rerun_packaging/pG_sweep_20021.json
  157675bfee445e7895f8158e9fd23f52397d8862ddd76fb4876b3315aeed6d40  data/rerun_packaging/pG_sweep_5003.json
  5308da17c442d8a5619f21d99b9a76efdbb75b8446b533fc9f7c2ccc897f335f  data/rerun_packaging/pcheck_mp.json
  11d4c13f15fe5b426ecab9d0d1c25b607d49a44cf83fc1d9edc4de311bf75e63  data/rerun_packaging/rr_pD5.log
  dd1871d142d11aeda11e2ab2c43925f3f370fdade592d95f52e0cf806e7a4ab2  data/rerun_packaging/rr_pF_weight.log
  77cc122d60818a1678acfd089b79310c718789e920b45b63651c5f71f0eb9575  data/rerun_packaging/rr_pG_sweep_20021.log
  9ec0fae3c336cc85f4ce93f23d5e3c1c076a9ff5d7b3bd20671c96d27662595a  data/rerun_packaging/rr_pG_sweep_5003.log
  7ac2edbb1a28b38ffd41b011f625dead02e0f0475bba5b9f0983692a76dab6aa  data/rerun_packaging/rr_pcheck_mp.log
  ece46a56d6260dac10c216531212f5c0f3a0984c783343efdb914de422b79b73  data/rows_1013.json
  0bff23df96d4c3229bbccf4c29affbe9cda54352ef957a01b77b3ed73cd3e8b0  data/rows_1019.json
  e586499c3f42447a101a43d803c5b97e36bb7360052cb24c9bd0f5b1b0be7d50  data/rows_1049.json
  23b402046532de1adc87487c4b97258d0920628c68e44987d9fbff51149985b8  data/rows_1061.json
  3e091916c8fcd0695a1c79d57557b6170c7e30827a9a0e58c59ef8b9c3bb910e  data/rows_1091.json
  7046fd5082c9203cda1fe8c2cc82cbae0564e880e4e04921169b2525fa289ab7  data/rows_1097.json
  d2a79e5f320de0ce2eeb6d8eba103cd5d46dda27333d505e299ef166bac0f9a8  data/rows_1103.json
  e0915f16404ae77f6e20a11bddd588315320fe36663faaa5a23773df894ba576  data/rows_1109.json
  bf76f0537ac55f8ed3d21e0a9c6ce09dc5ea3abc782ca36f6aae983bbb034198  data/rows_1151.json
  258336a899f064070138b43878ef6693a36d3c0c77a4789308d0a3c49f393f12  data/rows_1163.json
  98722d92c183c3cd20cbdc6a6e536acb02ce0e615b0d8fee23db8d69e71471f1  data/rows_1181.json
  0fcca67db232468b0e2677b377d348ad7095a72dd606e10ea6bf501d27ff9fa3  data/rows_1187.json
  45c0e476b335c8d8ad5d111236ac3686e55acca5e4362e5692c665af8929af50  data/rows_1193.json
  2e1fe012173e5963a1c3611751a8abe2f124ea43f09d6d239094bd6d524b1836  data/rows_1283.json
  e93977dcb41cd063d500c4756360ab9eb16d97e0024a09453dc25382b24abab7  data/rows_1361.json
  bcbf18b6d50e8a5ccef86773c44300a21fdee5f30b8359443771db8cf93ac682  data/rows_1571.json
  8280974eeaceff150e1f48bd687279e15b85433dae7d0e4b2ec3a5d53512895b  data/rows_167.json
  fbf5eb46236012524ee8eb6f728a78436734bdd0060646f4ffca4c70389bc76f  data/rows_1889.json
  83c3efbd33ee8ea1e9e45a218abfa5e715d875407ae74e8eb05d55354b7fa595  data/rows_5003.json
  c07e7f6ecfe39d4b78602f2c2559c67a74f071a74810783bbe6b6f3c6cf5507b  log.txt
  332dd015d86f115c9aa5c10a20dfc1efc89497e0b28ae6130ca0073c61638762  proposal.md
  fa81548e1e3fcc07709a54e4e3c551c8048de3c1de2f74811a4263bbce26b1cf  tables.md
```
The agent's scripts (copied unchanged into `compute/sage/positive_chase/`, byte-identical to the scratch copies; `l5core.py` and `fl_core.py` are the repository's, `cmp`-identical) and the code written at packaging:
```
  85efebe73a3be0daf902ddde278d56c908a26b694f672ccfc58f7855be2ccc1f  compute/sage/positive_chase.py
  5e0186b039eff3ac4d7fb3a52828f7b43773e78d83317407ced7226e39e66e3b  compute/sage/positive_chase/README.md
  9a83f64968744f3d22e492dd840f31d856cb8eaf8fd870410dd17e33eebf72f6  compute/sage/positive_chase/dr_forms_i5.py
  5f31f02d6fe6a13f6e75dd64885f6d93af74d493a20d16d7759c357b5f923653  compute/sage/positive_chase/dr_forms_lv.py
  7288c557f0f45ba17b3eec4daf4d89661b424111ac54ee793ebae302140dec4d  compute/sage/positive_chase/pA_assemble.py
  7c8aa9647d40329338826da3e4707cece0f0a6b27ad7b81e1e8da209f8d8cd87  compute/sage/positive_chase/pB_assemble.py
  dea9cf2d68bda54865eac76f01c1c6767bc828ff3ef0cac48cf93abc5ee3e38c  compute/sage/positive_chase/pB_rows.sage
  bd97e815ffc4fd12bc6b39cc2e131f0c9142b1ea92b5e85f50774b205c01f474  compute/sage/positive_chase/pC.py
  56224a13067dd5b9c591c77c0aface3a91cdcb8568c02666fe75f1df41c84691  compute/sage/positive_chase/pD3.py
  ab90cc7170d3743537c4d5ff58cd593b2e3be7aac28401502388546791e47345  compute/sage/positive_chase/pD4.py
  4e13f5ccd6d5d2d040cb6c5c2663635f5d6ebbab4c5e1b1d2dcbf32cc1b640f5  compute/sage/positive_chase/pD5.py
  bda7adb1d291bb8f5722c84e303093034e801a13a74f4c799cea41bf8f1358c4  compute/sage/positive_chase/pE2b.py
  058cbc4b9baa198b702c9f49376c4b2d5891b29cb7fd48cc3e248d433ee73d38  compute/sage/positive_chase/pE_controls.py
  f4df6e7cc5f1afb5561d624e58c5dd6e37e402a471ce81f6e7e152c79be6320d  compute/sage/positive_chase/pF_weight.py
  6bc86e135af66a63fc0ca8b7aa50279096411e75ec8cd1a20b519adce6fc6027  compute/sage/positive_chase/pG_sweep.py
  01b4647e10fd16a4073b772f498e1309d1367efb7447b3e52da116e724612825  compute/sage/positive_chase/pG_sweep_lib.py
  ce387f2d459baf98d60338d3c7cd4a232652f20391fb0d5ce859de2553e895af  compute/sage/positive_chase/pX_scan.py
  cd5657d01db3efcd07fc89f6d4ea60fd328d72671f0940c3ddfe835130f937c8  compute/sage/positive_chase/pX_zeros.py
  a1a27124a35436d2e566c74dc39125dfbfcca2a1de40d2b19230598e0cedf027  compute/sage/positive_chase/pcheck_mp.py
  ca4bdb06c8b3a4ec3ae5eeb807e4c9fc5f46d73147a4575fc152a2154835e638  compute/sage/positive_chase/pcore.py
  d9f136417fd53252df02e0f8d10f12f840e85cdddfcf2b31f5b9fdeaa4195c71  compute/sage/positive_chase/ptables.py
  87b838f5b3baef5e9dfb13ae8577579b154bbbea569673cec84255e774866527  compute/sage/positive_chase/ptest.py
  0059c090794549c36c1ca1e54b3cefbe4c62704004a1773539ee78ecdcda2ecf  compute/sage/positive_chase/runA.sh
  b05d7cee032b6ec2e647cfd3a621e3ecf6759655c22b37fbdefbbdac3756a0b8  compute/sage/positive_chase/runB.sh
  a3013c57eb19f940cf6d3a1c948e787d5d5c8dea951a63c549d42b8997291564  compute/sage/positive_chase/runBf.sh
  c622352e3655fe6c1b8ddec069a73db639676122c5dca8be598789650d008269  compute/sage/positive_chase/runC.sh
  d76731d7581c7e6f2e0ec5870618f93ba21a9c84efc9028a5abbd576f31ac6bf  compute/sage/positive_chase/runRext.sh
(the driver positive_chase.py and README.md are new at packaging; the others are the agent's, byte-identical to the scratch copies: cmp at packaging)
```
