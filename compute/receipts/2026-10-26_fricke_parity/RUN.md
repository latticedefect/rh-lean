# fricke_parity -- 2026-10-26

## Proposal
- QUESTION: Hints register C3 (H35, with H33, H53): does the Fricke parity carry the ghost and the conductor? W1: "the ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel; the Fricke-ODD channel is asymptotically negligible"; LIVE_PROOF: "the fermionic sector is ghost-free"; Tom: "or is the Moebius work I did giving you this more mechanistically"; the recipe FrickeParityGram (Lean, LocalWeil) never evaluated. At p = 5003 (N = 46) and 20021 (N = 185), supporting 1013 (N = 9) and 167 (module level), split the eta level's window data by the Fricke involution W = B_p(p) (e+- = (e +- We)/2, s+-(n) = <e+-, S(n) e+->): (a) does the odd-sector window form of L(eta) equal c*pen(orbitVec g, orbitVec h) for a Fricke-odd row (odd window test functions, orbit l^j < N, l = 2, 3), up to one positive scalar, and is the odd sector closer to a pencil Gram than the unsplit forms (0.77-1.00 pontryagin_index F; 0.88-1.00 gram_dual)? (b) is the conductor term log N0 * h^(0)/2pi of the eta level's own explicit formula carried entirely by the W-even part? Also (ii) the ghosts of the two sectors (module, orbits, window forms on an even cosine and a new odd sine span) and (iv) the trivial row.
- HYPOTHESIS: Written before the run (proposal.md): S = s+ + s- and D = s+ - s- (D(n) = <e, S(n) We>), so D(n) = 0 for n < N0 means s+ = s- = S/2 on the window, each sector's Lambda+- = Lambda_S +- Lambda_D is self-dual with conductor p, and the -log N0 that turns p into p/N0 is the leading log-derivative of D = s+ - s-, the difference: (b) refuted. The photon is W-even and W P_0 = P_0, so the module and Z0 have their one ghost in the even sector, but P_eta is photon-free: neither Fricke sector of the eta orbit has a ghost. The right side of FrickeParityGram lies in span{T(l^j)P_r : j < M}, M <= floor(log(N-1)/log l) + 1, so any Gram on k odd test functions has rank <= M; if Q_eta on the odd span has more than M resolved positive eigenvalues the recipe is false for every Fricke-odd row, every c > 0 and every coefficient map. Fixed-map distances stay >= 0.8 and match the random-row control.
- REFUTES: Hint (b): the conductor term splitting between the parities in proportion to their dimensions, or both sectors carrying conductor p. Hint (a): odd-sector distance at the random-vector control level (>= 0.7) at both levels; rank(Q_eta | odd) > M_max; fixed-map distances of the main candidate within 0.05 of the controls (random row, wrong frequency log m, swapped parities) or worse. Ghost claim: the eta even sector with kappa = 0. Part 0 (the packaged driver): S != s+ + s- or D != s+ - s- beyond 1e-11, s+ != s- below N0, or the first deviation of S from 6 a_eta not exactly at N0.
- NODES: RH_LocalWeil_pen_frickeOdd_nonneg, RH_LocalWeil_pen_orbit_eq, RH_LocalWeil_orbitGram_posSemidef_of_photonFree, RH_CMStrip_F_eq_conductor_form

The full proposal, written before any run (`proposal.md` born 2026-10-26 08:11:01 EDT, the first file in the agent's scratch folder; the first computation, `fp_window_mp.py 46`, started at 08:12:42), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, the same as the block at the top of `compute/sage/fricke_parity.sage`.
Register: `dag/plans/2026-10-26_hints_register.md` C3 (hints H35, with H33, H53); LIVE_PROOF.md section 0.4 item 4 (Krein space against the pencil Pi_1, how W acts), section 7.10 L6 / L9 (the recipe), section 7.12.15 (the Moebius fermion as U_p = W).

## How this receipt came to be (read first)
- The run happened on 2026-10-26 (scratch files timestamped 08:11 to 09:22, "about 1 h 16 min" by the agent's count from a "first launch" at 08:06 that no file shows; 1 h 11 min by the file times; jobs in parallel), on a shared machine at load 35 - 54 with another session's 15-process `sweep.py` running (the agent's count), executed by an Opus agent in a scratch folder outside this repository (`.../scratchpad/exp_fricke_parity/`), by hand, script by script. The data (json), logs, proposal.md, tables.md and the numbers of RESULTS.md are the agent's. **Only the exact-split part (Part 0) was rerun at packaging**; the window forms, the rank test, the recipes and the zero counts were packaged without rerunning.
- **Command lines.** The `fpb_*`, `fpw_*` and `fpl_*` logs end with the agent's command and `time` output, so those commands are recorded (below). The `fpa_*` logs and `fp_module167.py` / `fp_tables.py` do not; those commands are from the agent's RESULTS.md "Runtimes" block and each script's `Usage:` line. No log and no agent text records a version; the machine at packaging has SageMath 10.9 (2026-05-04) and the environment below; that this is what the run used is an assumption, not a record.
- `compute/sage/fricke_parity.sage` is the agent's `fp_build.sage` (the body) plus a call to Part 0 of the agent's `fp_analyze.py` (as `compute/sage/fricke_parity/fp_part0.py`, lines 5-127 of that file with four marked edits and a verdict tail, written at packaging), with five edits listed at the top of the file. The rest of the agent's scripts are copied **unchanged** into `compute/sage/fricke_parity/` (sha256 below; `README.md` there gives the run order and the inputs).
- **Part 0 was rerun at packaging** from the repository root, output to a scratch folder (`FP_OUT`), level caches from `FP_LEVELS` (the hecke_generator scratch folder): `sage compute/sage/fricke_parity.sage 1013 90 4` (6 s), `... 5003 2162 4` (10 s), `... 20021 34410 6 25 32 1209` (2 min 30 s on a machine at load 4 - 7; the agent's build took 15 min at load 35 - 54). Result: `fpb_<p>.npz` **byte-identical** to the agent's at all three levels (sha256 below), `fp_exact_<p>.json` equal to the agent's `part0` and `part_i_comb` blocks of `fpa_<p>.json` (every key, compared), the verdict line `IDENTITY (part 0) at p = <p>: holds ; ...` at all three. The files in this folder are the agent's (the rerun's output stayed in scratch).
- **Inputs read from outside this repository.** None from `new-physics`. The Brandt level caches `level_<p>.npz` (p = 167, 1013, 5003; keys `u`, `CM`, `Wperm`, `B<q>`, `primes`) were read from the hecke_generator scratch folder (`.../scratchpad/exp_hecke_generator/`; not in git; see the hecke_generator receipt's RUN.md; regenerable with `compute/sage/hecke_generator/build_level.sage`); sha256 of the three used: `level_167.npz` b7210d8f99ebe827e0433c0aba3ac1eed77c207878553fa69777dfd642efe619, `level_1013.npz` 9ee8497253850371caf9d8dc9f77a9d459641c3514feb17235819d7cd65e090d, `level_5003.npz` 708203f115c9c1522ca942cd2614427e5fe59a651004ccde44ac11141598487a (taken at packaging). At 20021 there is no cache; the build computes the module itself (CM cells 25, 32, 1209 from the run's command line). `fp_window_mp.py` is adapted from `intake/raw/research/sage_2026-10-24/pontryagin_index/mp_window.py` of this repository (read end to end by the agent; only its pure function `lambdas` is imported, by `fp_analyze.py`).

## Run
- commands (as recorded in the logs, in order of the file times; cwd = the scratch folder, level caches in the sibling `exp_hecke_generator/`):
  1. `sage fp_build.sage 1013 90 8 > fpb_1013.log 2>&1` (17 s), `sage fp_build.sage 5003 2162 10 > fpb_5003.log 2>&1` (38 s), `sage fp_build.sage 20021 34410 6 25 32 1209 > fpb_20021.log 2>&1` (15 min) -> `fpb_<p>.npz/.json/.log`. K = N0 N; the block rows go out to 4K + 1.
  2. `sage -python fp_analyze.py p` for p = 1013, 5003, 20021, a first time before the window json existed (stops after (ii), writes the rows S, D: 08:21 at 1013, 08:34 at 5003, 08:44 at 20021) and a second time after (09:22, 08:43, 09:15; 4 s, 20 s, 23 s) -> `fpa_<p>.json/.log` (reconstructed order from the file times; the arguments are the plain `p`).
  3. `sage -python fp_lambda.py 1013 30 0.025 3` (19 min 50 s), `... 5003 20 0.03 6` (17 min 54 s), `... 20021 10 0.03 5` (11 min 34 s) -> `fpl_<p>.json/.log` (zero counts of Lambda+- on Re s = 1; mpmath 40 digits, approximate functional equation, A-independence 1 against 1.25 for the sign).
  4. `sage -python fp_window_mp.py 46 12` (29 min 26 s), `... 185 12` (31 min 46 s), `... 9 3` (38 min 51 s, 3 processes) -> `fpw_<N>.json/.log` (the forms on the even and odd spans, two quadrature levels, 40 digits).
  5. `sage -python fp_module167.py` (1 s; the command is the agent's text) -> `fpm_167.json`; `sage -python fp_tables.py 1013 5003 20021 > tables.md` (the agent's text); `fp_show.py` is a printing convenience, its output was not saved.
- levels: p = 167 (module level only), 1013 (N = 9, N0 = 10, K = 90), 5003 (N = 46, N0 = 47, K = 2162), 20021 (N = 185, N0 = 186, K = 34410). Brandt data rebuilt in Sage from `BrandtModule(p).right_ideals()` with Sage's own convention (column b of M(n) = theta series of L_i conj(L_b), B(n) = M(n) diag(u)^-1); columns only for the three CM cells (D = -108) and a control set (a W-fixed class and a W-pair, seeded 20261026), to K = N0 N; gate: the recomputed columns against the cached B_q: deviation 0.0 at 1013, 5003 (q <= 43) and 20021 (q = 2, 3). W: the cached `Wperm` at 1013, 5003; at 20021 W is read off M(p) on the six columns (25 <-> 32, 1209 fixed; control 1667 fixed, 1503 <-> 1595), no global W.
- spans: even g_k = cos(2 pi k w / L) beta(w), k = 0..15; odd g_k = sin(2 pi k w / L) beta(w), k = 1..15 (new); L = log N, the smooth bump beta of `pontryagin_index/mp_window.py`, delta = min(L/4, 1/4).
- precision: Brandt columns exact (Sage integers); Gram algebra float64 (complex128); the float64 A(t) used for the recipes matches the mp comb and L^2 matrices to 3e-14 (the `[gate]` lines of the `fpa_*` logs); window forms mpmath at 40 digits with two quadrature levels, inertia counted at ten times the level difference (about 1e-37), the rank test and the floors from the 40-digit eigenvalues; Lambda_S for the zero counts mpmath at 40 digits. The fixed coefficient maps (lit, lin, bil, R_l) are the agent's choices registered in proposal.md; only the rank test is independent of them.
- versions: **the logs show none** (see above). At packaging: SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1 (`sage -python`).
- machine: Apple M5 Pro, 15 cores, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; the run's machine is the same by the agent's RESULTS.md: shared, load average 35 - 54).
- wall time: about 1 h 16 min by the agent's count (1 h 11 min on the file times), inside its 2 h budget; per script as above.
- repo commit at packaging: 84506abf5b1d99f1cd965586b02a5f868d86e937 (main, the base of branch exp/fricke-parity; the commit that adds this folder follows it). The run itself used no code of this repository except `intake/raw/research/sage_2026-10-24/pontryagin_index/mp_window.py` (adapted) and, through the level caches, `compute/sage/hecke_generator/build_level.sage`.
- log: log.txt (the agent's saved logs concatenated unchanged with headers)

## What was NOT done
- **Zero counts cut under load:** Lambda+- on Re s = 1 to T = 30 at 1013, but only T = 20 at 5003 and T = 10 at 20021 (the proposal said t <= 30). At 1013 T = 30 the Lambda- count is 36 against 39 for Lambda+ (smooth 38.7): the grid missed close pairs or a pair is off the line; they agree to T = 25.
- **No module-wide pencil split at 20021**, which has no global W (W is known on six columns only); the module-level W = +-1 inertias exist at 167, 1013, 5003. The sector algebra at 20021 is exact anyway (every vector used is supported on those columns).
- **The fixed coefficient maps are the agent's registered choices** (lit, lin, bil, R_l, with the dual frequency log(m/N0), the variant log(m/N) and the literal log m); other maps could give other distances, none below the free-coefficient floor. Only the rank test is independent of them.
- **The proposal's gate against `brandt_rows`** (S(n), D(n) against G[1,1], D at 5003 and 20021) was not run: no script reads `brandt_rows`; the check made is S(n) = 6 a_eta(n) below N0 with the first deviation exactly at N0, and the columns against the cached B_q.
- Lambda_S's own density 108 is cited from `level_explicit`, not recomputed. The Fricke sign is measured by A-independence, not by a modular-symbols match (none at p >= 5003).
- Not run: the Gross weights against L(f x theta_eta, 1); the dual-window comparison for the photon (symmetric) level; any statement for p > 20021.
- The agent's `.sage.py` (the preparsed copy Sage writes beside `fp_build.sage`) is not kept. Window forms, rank test, recipes, zero counts and module inertias were not rerun at packaging; Part 0 was.

## Files
All files kept in git are under 2 MB. **Left out of git:** the three `fpb_<p>.npz` (the build outputs: the Brandt columns, the recipe projections and the block rows; `.gitignore` line `compute/receipts/**/*.npz`; the 20021 one is 114 MB, the 5003 one 10 MB, the 1013 one 1 MB) with sha256 (the agent's, and byte-identical to the packaging rerun):
- `fpb_1013.npz` (1,053,522 bytes) `f92a5f0691e9ff148e34cad383b81a3bfcac3eba4a86d6866c2b4ffe0bebac7b`
- `fpb_5003.npz` (10,001,122 bytes) `b1a153cf3be120b1a3bc684a2750b3cdf3270c728d8a96215431cd1bf6b88b96`
- `fpb_20021.npz` (114,057,496 bytes) `dad8cba5f7eecbf7054001efe129512606627457af17fcbcf073672f79a1974c`
They regenerate with `sage compute/sage/fricke_parity.sage <p> <K> NCPU [cells]` (with `FP_LEVELS` pointing at the level caches for 1013 and 5003), and `fp_analyze.py` reads them. The level caches are named above, not copied; nothing was copied from `new-physics`.

In git: RESULTS.md (verdict, meaning, packaging notes, then the agent's report and `tables.md` unchanged), proposal.md, tables.md, log.txt, data/*.json (13 files), and the code: compute/sage/fricke_parity.sage (driver, Part 0) and compute/sage/fricke_parity/ (the agent's scripts, `fp_part0.py`, README.md).

sha256 (`shasum -a 256`, taken at packaging):

```
  6bb4feb4df3d301687088f7e8e3e46542c3401107f9acab2ef529640384fd982  proposal.md
  dbc32f5a307c69a2ed3f6ed28806f5dce71c2d85fe62ff76de0b79916c9c3c53  tables.md
  2178c11493b967cbdc26807d91e18d5124c8d55c05af0a94ca281f44aeaca030  data/fpa_1013.json
  a20bd27ee2b4d10faa3a76d79cf5e50b4dc92f295c0810a1848ff91136422813  data/fpa_5003.json
  70487889b8d7a617be815f3760d487256e24e4e423245833fd53cd3e7110d8ea  data/fpa_20021.json
  ab2a382d25e355921978639dc3452b8abd033fac936b3943d87abecf1aad6708  data/fpb_1013.json
  fa6dc3b69a24919dc8aa5404729b633e141446414ebd266dc0693c1a78e0294a  data/fpb_5003.json
  bfb56bcb9c1e082e95d8d430906ea6034677e447ebf142b7810793438e7394cc  data/fpb_20021.json
  941b1ecb440465610256fcf9a6de807db7ffa383fd88f3bdc680e868bbb77324  data/fpl_1013.json
  6959b68937b00c4ca0a7f3e1fd519c7f4abb4bb30564ba5f2eb2ca9b3365a557  data/fpl_5003.json
  ff55a6538f18c15e8b620e0abb3349ec60d9058a786de6a427e800d88d0946e1  data/fpl_20021.json
  d8dcbb83a5a5ff5649ee3c485357015f37a48a77b9e38947ab36d73637ebd018  data/fpm_167.json
  6ece77e534ef355a301c7071d5ffe973c7b36adfd2ea29293df7da616d9958f2  data/fpw_9.json
  d340c4156fa0355df7de68c86b250f3c109698e6a12c89a6b285383c19d2eb6c  data/fpw_46.json
  47251c068110b5bb10332e484f109e9c5b68d9fbb91ec2fdae895553af3090f8  data/fpw_185.json
```

The agent's scripts, compute/sage/fricke_parity/ (byte-identical to the scratch copies, `cmp` at packaging):
```
  afd603b38c8a83eeaf057b5636aa7b2fd1d7b19123135c2be70a4b4b8f51ad28  fp_analyze.py
  3684e6ec07bf86a756610ee86734aef7d7c164a341e92ae1e8cd6930dc63924f  fp_build.sage   (body of the driver)
  5c14eca4dcdeb63cc9476a393d935cc3d1e1a4b3f9fa2ff4241bc146027da5ed  fp_lambda.py
  eb1e1378f91862f7b0dab17686254eee79b0867c912a34a9aaa95cec422a29d5  fp_module167.py
  c7a4dafa4e8d978bf26d3f3ba37f123e2d469c580195b9b9b95eea1179c9776d  fp_show.py
  420c5170fca5f21abc8bc3112771511205c3735dcbb5e7731ced82164b4ab2bf  fp_tables.py
  0c5a5689be23707b5bb0d3fd958ca67a33367423a56b7f9b24f16536d16222a0  fp_win.py
  576cec0a462b980ad9f2eb90061802c065b0dbacb4379a916ef100606061646e  fp_window_mp.py
```
Written at packaging (not the agent's): `fp_part0.py` e3b449388f9caa77c08cb7ec1321b4f869a85d536f42363527338a0dff657ca7, `README.md` there, and the driver `../../sage/fricke_parity.sage` (sha256 in the commit; it carries its own edit list).
