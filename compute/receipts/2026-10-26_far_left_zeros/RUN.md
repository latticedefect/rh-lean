# far_left_zeros -- 2026-10-26

## Proposal
- QUESTION: Tom, 2026-10-26: 'is the far left windows just 2 and 3', then 'write it up in the notes unless you can find something else that connects'. The dual_remainder run found that the window form is made indefinite by the far-left zeros of Lambda_S (5003: 34 zeros, Re s in [-18.2, -3.3], heights 78 - 3400; the one at -12.20 + 145.6i weighs 8.3e13), the mirror s -> 2 - s of the zeros of P_D(w) = sum_n D(n) n^-w at Re w in [5, 20]. Are they the Ward zeros at 2 and 3? If not, what are they: for Re w large P_D is dominated by its first terms past the window, which gross_waldspurger I5 gives, D(n) = 2 r_K(108 n - p) for 108 n < 2 p. Are the zeros those of the ideal-count series sum 2 r_K(108 n - p) n^-w (23 of 23 at 5003), and how do they scale with p (5003, 20021, 50021)?
- HYPOTHESIS: Orchestrator, 2026-10-26, before the test (LIVE_PROOF 0.4 item 10, hint H84, quoted verbatim in proposal.md): the far zeros are the zeros of the Dirichlet series of the ideal counts of 108 n - p, at Re w ~ N0 log|D(n+1)/D(n)| with height spacing ~ 2 pi N0, N0 = p//108 + 1; they scale with N0, so they march left linearly in p and their window weights e^{|beta - 1/2| L/2} grow. Agent's priors and mechanism (proposal.md section 1, written before the run): with n = N0 + k, n^-w = N0^-w exp(-w log(1 + k/N0)), tau = w/N0, z = e^-tau: F(w) ~ Q(z) = sum_k r_K(m0 + 108 k) z^k / r_K(m0), m0 = 108 N0 - p; the two-term balance does not locate individual zeros (the Newton polygon is nearly flat); the polynomial picture is expected to break at N0 = 47 (the curvature correction is O(1)); LIMIT p -> infinity with m0 fixed: F(N0 tau) -> sum_k r_K(m0 + 108 k) e^{-tau k} / r_K(m0), the m0 mod 108 component of the theta series of Z[omega], not zeta_{Q(omega)} scaled.
- REFUTES: Agent (proposal.md): P1 reproduce: the zeros of F in [5, 20] x (0, 1200] at 5003 by an argument-principle count and Newton; PASS if all 23 receipt zeros are reproduced to 1e-6 in w and the count on the box equals the number located (extra zeros are reported as ones the receipt missed); floats vs mpmath (dps 30) to 1e-10. P2 I5 only: the same machinery on sum_{108 n < 2p} 2 r_K(108 n - p) n^-w; PASS if every receipt zero with Re w >= 8 has an I5 zero within 0.5 and the counts agree. P3 scaling at 20021 and 50021: (P3a) the box [5, 20] x (0, 1200 N0/47]: PASS for 'march left linearly in p' if the median Re w grows like N0 and the mean spacing like 2 pi N0 within a factor 2 (stated in advance: a fixed band caps Re w at 20, so the first clause cannot pass); (P3b, added before the run) the scaled box [5 N0/47, 32 N0/47] x (0, 1200 N0/47]: count within a factor 2 of 23, median Re w/N0 within 25 %, spacing/N0 within a factor 2. P4 window weights of every located far zero on the cosine span, validated against the receipt (8.3e13, 2.6e9, 4.5e8); does the dominant weight grow or shrink from 5003 to 50021. P5 control: the photon row's dual has no zero on the box. The driver (cheap part): any item of its rule failing.
- NODES: RH_CMStrip_completed_swap, RH_BrandtProbe_exists_stripLevel_principal

The full proposal, written before any zero search (`proposal.md` written 2026-10-26 20:45:10; the first computation, `fl_rk_check.sage` and `fl_rows.py` at 20:48:01 and the first zero list at 20:48:39, followed), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, the same as the block at the top of `compute/sage/far_left_zeros.py`. The NODES line is new at packaging (`proposal.md` lists none): `RH_CMStrip_completed_swap` is the sealed node completed(S,D,q)(s) = -completed(D,S,q)(2-s) through which the zeros of Lambda_S at s = 2 - w are the zeros of the dual series P_D, and `RH_BrandtProbe_exists_stripLevel_principal` the sealed node that produces the strip level with the D row whose cached values the run reads; no Lean was written or run.
Register: `dag/plans/2026-10-26_hints_register.md` H84 (moved to TOUCHED by this run), H78 and H82 (a line each), H85 (new); LIVE_PROOF.md section 0.4 items 7 and 10, section 0.5.

## How this receipt came to be (read first)
- The prediction tested is the **orchestrator's**, written in conversation on Tom's "is the far left windows just 2 and 3" and "write it up in the notes unless you can find something else that connects", committed on `notes/far-left-zeros` as section 0.4 item 10 and H84 (f9326ca) and quoted verbatim in `proposal.md` before the run; the proposal's priors, the mechanism of its section 1 (the limit statement is there, before the run), the pre-registered readings P1 - P5 and the exploratory E1, E2 are the agent's. The run happened on 2026-10-26 (scratch files timestamped 20:45 to 21:10 EDT: proposal 20:45:10, first computation 20:48:01, the 5003 zeros 20:48:39, `analysis.json`/`tables.md` 21:07:30, RESULTS.md 21:10:28: 25 min from proposal to report, which is also the agent's own count of wall time), executed by an agent in a scratch folder outside this repository (`.../scratchpad/exp_far_left/`), by hand, script by script. The model of this agent is not recorded in its files. The data (json), logs, proposal.md, tables.md and the numbers of RESULTS.md are the agent's. **At packaging the cheap part was rerun with a new driver and every one of the agent's scripts was rerun from the same rows with the kept (final) versions: every zero list, weight, check and the tables are equal to the agent's (bit for bit for the zeros), and `tables.md` is byte-identical** (below).
- **Command lines.** No log records a command line; the order and the arguments are reconstructed from the scripts' headers, the `meta` field (kind, p, box, cell, hcap, ystart) of every `zeros_*.json`, the `src` fields of the `weights_*.json` and the file times, and given in `compute/sage/far_left_zeros/README.md`.
- **Edits after runs (from the file times).** `fl_core.py` was last written at 20:57:31 and `fl_run.py` at 20:58:54 (the edit that added the `YSTART` argument and the `ystart` field of the json, which is why the zero files born before it have no such field); `fl_weights.py` at 21:00:39 (the version of the 20:51:55 validation run and of `weights_E3_5003.json`, 20:59:54, listed zeros without a `reliable` field and in another order). The earlier versions are not kept and the agent's report does not mention it. The agent's second 20021 run (`..._rerun`, 20:58:36, after the `fl_core.py` edit) equals the first (20:51:43) bit for bit. At packaging the final versions reproduce every earlier output (`data/rerun_packaging.txt`), so the edits did not change a number.
- **Bugs and repairs.** The agent reports none beyond the killed first single-process attempt at the 50021 box (`log_P3a_eta_50021_killed_first_attempt.txt`, in `log.txt`; the box was then split into six height chunks at nice 5). The real-axis minimum of F on [4, 40] (`log_P1_realaxis.txt`, 1.6502 at 40.0) came from an inline command that was not saved as a script; the driver recomputes it (min F = 1.650194 on 3601 points). The output of `fl_proxy.py` was not saved; it was regenerated at packaging and kept (`data/rerun_packaging.txt`).
- **Rerun at packaging** (from the repository root, `sage -python`, Sage 10.9, load 6 - 9 on 15 cores). (1) `FL_OUT=compute/receipts/2026-10-26_far_left_zeros/data/rerun_driver nice -n 5 sage -python compute/sage/far_left_zeros.py` (33.5 s): the rule (6 items) prints `CHEAP PART at p = 5003, 20021, 50021: hold`; I5: 46 / 185 / 463 values, 0 mismatches (also against Sage divisor sums at every m); r_K sieve against Sage 0 mismatches (`ideals_of_bdd_norm` m <= 3000, 2000 random m <= 4.5e6); P1: winding 23 = located 23 on both grids, max difference to the receipt zeros 1.17e-13, grids agree to 1.19e-13, no extra zero, min F on [4, 40] 1.650194, max |F| at the zeros 2.2e-14, floats against mpmath 1.06e-12; P2: I5 winding 23 = located 23, Re w >= 8: 11 zeros, max |dw| 0.0250, all 23: 0.3336, mpmath 1.14e-12. Its three zero files and two mpcheck files equal the agent's (`zeros_*`: bit for bit in every zero, residual and stats; `seconds` aside). (2) The agent's scripts in a work folder (a copy of `compute/sage/far_left_zeros/` with the one hard-coded path of `fl_analyse.py` changed to this worktree's copy of the `dual_remainder` receipt): `rest.sh` (the 5003, 20021 and gap boxes, I5 versions, P5, E3, the mpmath checks, E2, E2b, `fl_rk_check.sage`), `chunks.sh` (the six 50021 chunks, 3.7 min in parallel), `post.sh` (merge, compare, weights, mpmath weights, proxy, analyse); the commands and the comparison are in `data/rerun_packaging.txt`: all json equal, all logs equal after removing time stamps except the three listed there, `tables.md` byte-identical.
- **Inputs read from outside this repository.** `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz` (sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532), `rows_20021.npz` (d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad) and `rows_50021.npz` (6ee88cc2cacf2fc2893118e34a0b02c799c8b5ea83839d0cdae7f1bf84b01e74), read-only, in place, through `fl_rows.py` (arrays `D_f{0,2,2}_r1` and `cusp[0]`); nothing from new-physics is copied into this repository. In this repository: `compute/receipts/2026-10-25_dual_remainder/farzeros_5003_5_20_1200.json` (the 23 receipt zeros), `farzeros_5003_all.json` and `forms_5003_19.json` (the weight-code validation; the latter the packaging check of A0).
- **Lean read.** The Lean was read directly because `lean_declaration_file` returned "No declaration available" for the fields of `StripLevel` and for `completed`: `Definitions/Def_RH_CMStrip_StripLevel.lean` (`D : N -> C`, `dual_window : forall n, n < N -> D n = 0`, `dual_bound : ‖D n‖ <= 6 n^{3/2}`, `fricke`) and `Definitions/Def_RH_Theta.lean` (`completed S D q s = int_1^oo theta_S t^{s-1} - int_1^oo theta_D t^{1-s}`). No Lean was written or run.

## Run
- commands: reconstructed in `compute/sage/far_left_zeros/README.md` (run order); the driver `compute/sage/far_left_zeros.py` is the cheap part.
- levels: p = 5003 (N0 = 47, N = 46, m0 = 73), 20021 (N0 = 186, N = 185, m0 = 67), 50021 (N0 = 464, N = 463, m0 = 91), from the cached rows (NMAX = 7560, 34275, 214419). Boxes: 5003, [5, 20] x (0, 1200] (P1, P2, P5), [5, 32] x (0, 1200] (P3b) and [20, 29.31] x (0, 30000] (E3, exploratory); 20021, [5, 20] x (0, 4748.94] (P3a), [19.787, 126.638] x (0, 4748.94] (P3b); 50021, [5, 20] x (0, 11846.81] in six height chunks (P3a), [49.362, 315.915] x (0, 11846.81] (P3b), [20, 49.362] x (0, 11846.81] (the gap box). Limit: m0 in {73, 67, 91}, N0 up to about 2e4, tau-box [5/47, 32/47] x (0, 2 pi] (E2), and the 18 classes m0 = 1 mod 6 (E2b, tau in [0.03, 2] x (0, 2 pi], K = 2000 terms).
- method: the argument principle on a grid of cells (the winding of F around each cell, adaptive boundary sampling: consecutive samples need |darg F| <= 0.5 and h|F'/F| <= 0.5 at both ends, else the interval is bisected), recursive bisection of a cell with winding k > 1 into boxes of one zero, then Newton on the full series (|F| <= 1e-12 required). Every box reports its total winding, and it equals the number of zeros located in every run. **The sampling rule is a heuristic, not a certificate; no completeness certificate is claimed.**
- precision: float64 numpy with terms truncated where the dropped weight is <= 1e-15; floats against mpmath (dps 30, exact integer D, all n <= NMAX, six Newton steps from the float zero) 1.1e-12 at 5003 (full row and I5 series); residuals |F| <= 4e-14 at 5003 and in every scaled box, up to 1.2e-12 at heights about 1e4 in the fixed windows at 20021 and 50021 (the float64 floor: the phase y log n is about 6e4 there; |F|/sum|terms| <= 5.5e-14 for all 1123 entries), three entries above the registered 1e-12 (two distinct zeros: RESULTS.md, packaging notes). Window weights: float64 trapezoid with log scaling, reliable where |v|/int|g ker| >= 1e-12, mpmath dps 60 for the highest-ranked unresolved zeros (validated to 3e-4 in log10 on the dominant float zero, and at 20021 and 50021 on a resolved one). The rigorous Deligne tail beyond NMAX at the left edge Re w = 5 is 6e-5 (5003), 3e-4 (20021), 3e-5 (50021), at most 1.4e-6 by Re w = 6 (zeros with Re w < 6 carry a location uncertainty of order 1e-4 to 1e-3).
- versions: the logs show none; at packaging SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, mpmath 1.4.1 (`sage -python`); that the agent's run used these is an assumption, not a record (the packaging rerun equals it).
- machine: Apple M5 Pro, 15 cores, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; shared).
- wall time: 25 min from proposal.md to RESULTS.md on the file times (the agent's own count: about 25 minutes). The driver: 33.5 s; the full rerun of the agent's scripts about 6 min.
- repo commit at packaging: f9326ca (branch exp/far-left-zeros, cut from main f9326ca; the commit that adds this folder follows it). The run itself used no code of this repository.
- log: `log.txt` (every log of the agent concatenated unchanged, in file-time order, with headers).
- **Repairs and departures:** (1) the edits after runs (above); (2) E2b, E3, the mpmath weights and the saddle proxy are post-P3 additions, labelled so in the report; (3) the proposal's I5 range is 108n < 2p, not the brief's n < 2N0 (it omits n = 2N0 - 1, which I5 does not give); (4) P3a read with the caveat the proposal stated in advance (a fixed band caps Re w at 20); (5) the 50021 P3a box was split into six height chunks, each chunk's winding being its own count.

## What was NOT done
- **No completeness certificate.** The sampling rule is a heuristic (two grids agree at 5003; every winding equals the located count), the tail beyond NMAX is bounded rigorously only at Re w >= 5 and by a Deligne estimate, and the float64 phase resolution fails at heights about 1e4.
- **No search of Re w < 5** (the band -3 < Re s < -0.99 stays uncertified) **and none above 1200 * N0/47 in height**, except the exploratory 5003 strip Re w in [20, 29.3] to Im 30000 (E3). At 50021 zeros out to Re w = x_max = 162 could exist at greater heights (Bohr-Jessen) and were not searched, so the dominant weight at 50021 is over the zeros located only.
- **No window form or inertia recomputed:** P4 is single-zero weights only (`dual_remainder` computed the forms at 5003; N = 185, 463 are still not computed).
- **The theta-series identification of the limit was tested only through r_K** (the values of r_K and the zeros of Q_inf, not modularity); the limit statement is a proof sketch that assumes I5 for every p, verified at three levels here (and at the first window break at 174 primes in `gross_waldspurger`).
- **The k >= 2 extension of I5 (n >= 2N0) is still unknown:** P2 shows it is not needed for Re w >= 8 (the match with the full row is 0.025 there and improves with Re w), and the driver's information line shows D(2N0 - 1) = 2 r_K(108n - p) at all three levels without a claim.
- **No Lean was written or run** (only read: the fields of `StripLevel` and `completed`, directly, because `lean_declaration_file` returned "No declaration available"). The two Lean candidates in RESULTS.md are the agent's text, not compiled.
- Not computed here: other levels than 5003, 20021, 50021 (the limit E2 builds the I5 series at primes p = 108 N0 - m0 up to N0 about 2e4 but does not use Brandt data there); the claim that the dominant weight is not monotone in p rests on three levels.

## Files
All files kept in git are under 2 MB (the largest, `data/weights_50021.json`, is 81 KB). **Nothing in this receipt is a `.npz`** (the agent wrote none; the input rows are read in place). Left out of git: nothing (the sha256 of the three input rows are above).

In git, folder files and data/ (sha256, taken at packaging; RUN.md itself is not listed):
```
  0f78df4675ee01080cfaa158d1aa6f9db866f92a48cbf38820018fc502e4497e  RESULTS.md
  46c914a41fd840966d4539164934ad11554bea3d6427b5b5909fab5aed670cba  data/analysis.json
  199b1f0df38cafde9db6fa8e4951de09da3eddf82cd73e8f22c324d0ddb46428  data/limit_E2.json
  92eb4aafc49da84a1c25aef5323d698e5c69b8c177cad9982f23b4b65284e637  data/mpcheck_P1_eta_5003.json
  9c48b0e214dd2ec26034cceb76087a614741d9b2c49e16c94e0a7acee40a3505  data/mpcheck_P2_i5_5003.json
  3a7efe56169e1bfe304c46dfb49ae53f209a75b39fcc4ba16f192580453afbd4  data/qinf_classes.json
  159c984263548d521e6c6947dfd80dbfa5390410ed84af4ba27396e8bd0e41e4  data/rerun_driver/fl_driver.log
  b7d1b81e764a5083c316b6f5167a974f26f52aef8176de47ce351ca88b2cbba1  data/rerun_driver/fl_rule.json
  92eb4aafc49da84a1c25aef5323d698e5c69b8c177cad9982f23b4b65284e637  data/rerun_driver/mpcheck_P1_eta_5003.json
  9c48b0e214dd2ec26034cceb76087a614741d9b2c49e16c94e0a7acee40a3505  data/rerun_driver/mpcheck_P2_i5_5003.json
  0592f3a7b35d0d7ba0069ffc7f2ed19b93b384024d05194cb2c8f360b12eb921  data/rerun_driver/zeros_P1_eta_5003.json
  9692aa2e900d84eb3afd6113bb72d4efdab6b37f6aea7680e7cb47ca1cc17cfc  data/rerun_driver/zeros_P1_eta_5003_grid2.json
  35ab5e91e73531b246fbde28bf385a0460cf6655011a623e85d81d952a7e2a01  data/rerun_driver/zeros_P2_i5_5003.json
  479eb63aa27388fd79907315b9021566811d2da494c3ec19baff28d199f42c00  data/rerun_packaging.txt
  d3f892499f45ea6edac4996fa4536b1096786203dc17f944f2ac72ffbbd4ec45  data/weights_20021.json
  e27f6b974ef08e05d857798dd3a96d55d1a582a1b1ff9a106fe22efe5858b365  data/weights_50021.json
  336678992acc141f4fbeb6db6ebffd29694399ecff4c5b47f4e32ce3f4ba7ba7  data/weights_5003.json
  8c73ad55af5efb3a86d92a64ea9d4854e60843f9c187cdb5ee17ee3c30c3dfd5  data/weights_E3_5003.json
  e517eb973c490db1b152167f01648bbb34c6973cfe421e8001225a0af250bfda  data/weights_mp_20021.json
  ee269fccb6d1b91c336c1d4a5e1a694e5ccdb8f80c4a8848a6f0585462494049  data/weights_mp_50021.json
  be7d88d4364f7f8160f828a34ed122493430e70c4316bc856ded8ed1466e8d9a  data/weights_mp_5003.json
  5d7099837dda2d294714ac694aa3f1681f12e0023d571405bb94bb385e6d5105  data/weights_test_5003.json
  ee2e149a87a739596b41f28d80b5d27c911055c26035ab48017946159f168b9b  data/zeros_E3_high_eta_5003.json
  d30c16476523154a6fef927826e76b242513808fbac429da84c1b7b4641d642e  data/zeros_P1_eta_5003.json
  8e14afcccbadba526ea38012625a8f18db8da674e943be465690c5a50dbbb135  data/zeros_P1_eta_5003_grid2.json
  3edc1569cccfc3c3024a09a014d5b916c363b66cb19595b5a19c95476f598bc7  data/zeros_P2_i5_5003.json
  47b54a08e8e97b65d591fba65fd7546a0c37f5ce6895c7bbfe45d9833725ec36  data/zeros_P3a_eta_20021.json
  03579956269c04247789d15e1fb79e1f8cdff66c18442ccb7747e595c1782832  data/zeros_P3a_eta_20021_rerun.json
  5d11c6bcd77b9c973a046ec25d5095be88ce8321902ebf9166f2dfc9adc7e24f  data/zeros_P3a_eta_50021_c0.json
  57e3a513757c44cee59b325e63d89a9d3a927772997fe01b5b848533bda6f01e  data/zeros_P3a_eta_50021_c1.json
  6b86d4bb43ba24dcf5cd2781ea027d56b7bbdfd791232245c613836fe2790302  data/zeros_P3a_eta_50021_c2.json
  0c062560d68ecc19e9800151c4f3fed315e9286b16b1a61b3dd7f9dcb901b6a5  data/zeros_P3a_eta_50021_c3.json
  cf861b2b97791315f25cef8cf6f47491d6a09e52894292d5431db1c4a462eec2  data/zeros_P3a_eta_50021_c4.json
  ac93fb2d0a6ed90b434f626d4cbabcaa80c5de7b35c9fc21fc4c8e63485e8b2f  data/zeros_P3a_eta_50021_c5.json
  d9698f3b762ca17c516511e84858ea96fc1afecf035fb731c91638c9c51630a8  data/zeros_P3a_eta_50021_merged.json
  c4255925a0e3b7637dd5e23e3ec2e277e26eec7562657f44f94152333d74379f  data/zeros_P3a_i5_20021.json
  19b6fc50596feaa00d325eeb791af7a80b94bb13873a30e914dd11377150f41a  data/zeros_P3a_i5_50021.json
  2ce7c6beec42f106cb7286366d34a5a2e916f0758be88350d317652f8280f959  data/zeros_P3b_eta_20021.json
  da477e56e33d1a34d5c55891f1c81ddea1714eb2bfe9f30c2768d80092545a8c  data/zeros_P3b_eta_50021.json
  b74f2e9d06de8a15220a54df8181f57d66d1e66272161e753a672a3a5542cb4b  data/zeros_P3b_eta_5003.json
  79dd96d709add6c12b8ce2cb1349821c02f01cce2a6c362532b33308d3bc28e0  data/zeros_P3b_i5_20021.json
  b1529d9439d919ba4767605182a51fd7d921c4cad0d171c8f9ad1781574ea391  data/zeros_P3b_i5_50021.json
  63bd5beaad6e519db1da9e9efc92e55ea475b505edcfc557fb1be21658a0d6a6  data/zeros_P3b_i5_5003.json
  276d509d68e0694ce07e58fa71d893e95056f71b240f8465cdce273bec4af4b1  data/zeros_P3gap_eta_50021.json
  b26982205e30311410f03eb3dbfeee8a7d363cdc9264f2b93f46dad07f185637  data/zeros_P3gap_i5_50021.json
  5ddbdc1fce4b03cf23ce7a83a01631d95fd5b6580ab5c42b81a78dcb0e0f0dd7  data/zeros_P5_photon_5003.json
  f84837deb6f2ff051e7080e0d1b364aad47e89d52cb60e0769c5166cff8e72b6  log.txt
  fdbcd0d34159beb33b8a345e070f4a6fb147f1c92ff1dfda70fd86c424188856  proposal.md
  b13d227346db86b63777fa185d21464cdc87850d2b511a87f106867ce8a15323  tables.md
```

The agent's scripts (copied unchanged into `compute/sage/far_left_zeros/`, byte-identical to the scratch copies) and the code written at packaging:
```
  94b976dbbe2e2a27c01f6e97ae679c5bdd54e805a7b9222bd4ee302e74596a19  compute/sage/far_left_zeros/README.md
  db70e0cdf66543b88c22a40e63736031eae54a59f33e56356ae6ef8868dd5046  compute/sage/far_left_zeros/fl_analyse.py
  17f2a7a08f3ca691a59a22b7fd0c7c719ed7aeffe1885c06649ed1ce7a1dbca7  compute/sage/far_left_zeros/fl_compare.py
  ee8d59910de74267cb3209df7c6e1ff87eca4ef94abec466505db3f2f07044fb  compute/sage/far_left_zeros/fl_core.py
  6540cb41847bb1335c7117d24859241eb534b3d08cbf76efca4a63cd630882e6  compute/sage/far_left_zeros/fl_limit.py
  dda5ed5658bad0379d0a354c2f0a6f129f24ff4870c32db7d8dce355b6ace469  compute/sage/far_left_zeros/fl_merge.py
  2ab5d3b16ac97914185024f217a89080469c41075723717938b33e9cfd5f4d81  compute/sage/far_left_zeros/fl_mpcheck.py
  703de4f06ab023516cefd81c2ff9715e8bd7085b956d8b4e5a089a46f4fc17da  compute/sage/far_left_zeros/fl_proxy.py
  e870f4b718034fb6ea7d25db89643e0380777138f32f949fced5f9082bed87c3  compute/sage/far_left_zeros/fl_qinf_classes.py
  52c8017a5530b6a5abc7c3acf0cf8d45bc4889711508c3774b18f78a11dd70ea  compute/sage/far_left_zeros/fl_rk_check.sage
  e9a63f9219074e06a3874a558c80973e85cc89a5cc04f1af2b91b86b94cd88d7  compute/sage/far_left_zeros/fl_rows.py
  d41cfb5447d6f4fb92a0787c2d6d99dcf993519c5a37ebc6973e327c9137b4ef  compute/sage/far_left_zeros/fl_run.py
  1574b215be37bc965a1cc998390953254f3e29b1813d895228ad9d61dad1dcf1  compute/sage/far_left_zeros/fl_weights.py
  07637be429a1879803803a922b11f97f33a84679aa3d07895e601bf57814eff2  compute/sage/far_left_zeros/fl_weights_mp.py
  28762c446ad20d12048666f72407e46c78fa033ef80227e7799cd00fcdd6a330  compute/sage/far_left_zeros.py   (the driver and README.md are new at packaging; the others are the agent's)
```
