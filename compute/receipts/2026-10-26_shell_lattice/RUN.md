# shell_lattice -- 2026-10-26

## Proposal
- QUESTION: LIVE_PROOF 0.4 item 9 / H80 (Tom, 2026-10-26: 'they are different or the same thing seen different?', then 'or the pencil but write the above down in the logs and lets chase/test it'): the front-law run measured the edge g(u) = theta_S(u) - 6 theta_eta(u) = u^-1 sum_{j,m} c_jm e^{-X(ju + m/u)}, X = 2 pi sqrt(p)/108. Is there a lattice reason for that form, and what are j and m? Is the swap (j,m) <-> (m,j) (u -> 1/u) the swap of the two null coordinates of a split rank-2 (signature (1,1)) object built from the quaternion order over the three CM(-108) points, and is that the same thing as the thesis's Galois swap sqrt5 -> -sqrt5 of the Elser-Sloane shells? Derive the edge at 167, 1013, 5003 from the Hom lattices L_ab (script 70's method); exhibit the split rank-2 sublattice whose norm form is jm, or show there is none; read c_11, c_14 - c_41 and the sign of C from it and compare with the measured values; decide whether a (1,3) shell exists for a lattice reason; and whether kappa(p mod 27) is the cubic residue symbol of p.
- HYPOTHESIS: Register (H80, UNTESTED): the two shells are one conjugation; at the real place the run's null-coordinate swap and the thesis's sqrt5 -> -sqrt5 are the same involution (Q(sqrt5) x R = R + R); over Q one is split and one is not. If the coefficients come out of the split sublattice the two pictures are one object; if not they share only the real-place shadow. The agent's derivation before the run (proposal.md, M1): with B = K + KJ, K = Q(mu), mu^2 = -27, every x in L_ab splits as alpha + beta (alpha in K, beta in KJ), n(x) = n(alpha) + n(beta); partial Poisson summation on Lambda_ab = L_ab cap K only (rank 2, Gram det 27 if primitive of disc -108) gives g = u^-1 sum c_jm e^{-X(ju + m/u)} exactly with j = 108 n(beta)/p and m = Q*(xi), Q* the adjugate (disc -108) form, PROVIDED j is integral; m ranges over values of disc -108 forms {x^2 + 27 y^2, 4x^2 +- 2xy + 7y^2} = {0, 1, 4, 7, 9, 13, 16, ...}, and 3 is not a value of any primitive form of disc -108 (a form [3, b, c] of disc -108 is imprimitive), so no (., 3) shell, and if the j side is also a disc -108 lattice, no (3, .) shell.
- REFUTES: Register: H80's 'same object' reading is refuted if the shells do not come from a split rank-2 structure in the order (no integral j, or c_jm not reproduced), or if the identification of the swap requires the Galois map of Q(sqrt5) rather than a lattice swap. Agent (proposal.md): P1 (decomposition exact): sum_ab eta-bar eta theta(Lambda_ab) = 6 theta_eta coefficient-wise to NMAX, and the shell sum reproduces g(u) on [1/3, 3] to 1e-10 relative at 5003 / exactly at 167; any mismatch beyond rounding refutes. P2 (split sublattice): the nonzero c_jm sit on (j, m) with j, m values of disc -108 forms and the swap is realised by a lattice map exchanging the J plane and the dual CM plane; refuted by non-integral j or no such isometry. P3 (coefficients): |c_11|/sqrt(p/108) equals the measured kappa to 1e-5 at every level, the sign of c_11 equals the sign of measured C at every level, c_14 - c_41 agrees with the measured Delta to 1e-2 where measured cleanly; refuted by any kappa off by > 1e-3 or any sign wrong. P4 ((1,3)): 'no lattice (1,3)' passes if 3 is not represented and the lattice-predicted g at 5003 matches the measured g with nothing fitted (residual < 1e-6 of g on [1/3, 3]). This driver (exact part): any of the checks of the rule below failing at p.
- NODES: RH_CMStrip_F_sub_L_eq

The full proposal, written before any run (`proposal.md` last written 2026-10-26 12:19:48; the first computation, the first `sl_167.json`, is dated 12:22:14), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, the same as the block at the top of `compute/sage/shell_lattice.sage`. The NODES line is new at packaging (`proposal.md` lists none): `RH_CMStrip_F_sub_L_eq` is the sealed node whose three-piece form of E the lattice Bessel series is compared with (`sl_verify_mp.py`); no Lean was written or run.
Register: `dag/plans/2026-10-26_hints_register.md` H80 (and H79, H78; H81 is new from this run); LIVE_PROOF.md section 0.4 items 9 and 8, section 0.5.

## How this receipt came to be (read first)
- The run happened on 2026-10-26 (scratch files timestamped 12:19 to 13:04 EDT; first computation 12:22:14, last output `tables.md` 13:04:26, RESULTS.md 13:04:41: 45 min from proposal to report), executed by an agent in a scratch folder outside this repository (`.../scratchpad/exp_shell_lattice/`), by hand, script by script; the agent's count is "about 25 min of CPU on at most 2 workers, load 5 - 36 from other jobs" (the `time -p` lines of the 13 final level builds add to 3.4 min of user time; the survey ran 12:30 to 12:58 on two workers). The model of this agent is not recorded in its files. The data (json), logs, proposal.md, tables.md and the numbers of RESULTS.md are the agent's. **The exact part was rerun at packaging with a new driver (`compute/sage/shell_lattice.sage`) and reproduces the agent's json byte for byte at 167, 1013 and 5003** (below); the numeric scripts, the survey, the Galois check and the bound were packaged without rerunning.
- **Command lines.** `run_levels.sh` records the 13 level builds (`/usr/bin/time -p sage sl_build.sage p JM`, two at a time; the `real/user/sys` lines are at the end of each `sl_build_<p>.log`). The rest are reconstructed from each script's header and the file times: `sage sl_c11_survey.sage lo hi step` (arguments not recorded; `survey_a.jsonl` has the 379 primes 167 ... 5987, `survey_b.jsonl` the 124 primes 6011 ... 19997, run in parallel from 12:30), `sage -python sl_num2.py p` for seven levels, `sage -python sl_verify_mp.py`, `sage sl_aggregate.sage`, `sage sl_wfixed.sage 167 1013`, `sage sl_galois.sage`, `sage -python sl_bound13.py`, `sage sl_survey_check.sage`, `sage -python sl_tables.py`. No log records a version; the machine at packaging has SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, mpmath 1.4.1 (`sage -python`); that the run used these is an assumption, not a record.
- **The two bugs, as the agent reports them and as the files show (labelled; the buggy outputs that survive are kept).**
  1. **`QQ % 1` is not the fractional part.** The first exact run (12:22 - 12:23, `sl_167.json`, `sl_1013.json`, `sl_5003.json`, first versions) took the phase of a coset pairing as `ph % 1` with `ph` a Sage rational; in Sage `QQ % 1` is not the fractional part, and the c_jm came out independent of p. It was caught by the float cross-check `dbg.py` (12:25; it recomputes the table with Python `Fraction` and `% 1`), fixed (`ph0 - floor(ph0)` in `sl_build.sage`), and every level was rerun (`run_levels.sh`, 12:27 first pass; final pass 12:48 - 12:50). **No number in RESULTS.md comes from the buggy run.** Those first outputs were overwritten and no copy exists: nothing of this bug is kept, and the stdout of `dbg.py` and of the first `sl_num.py` was not saved.
  2. **An enumerator float-boundary bug at n = 60.** `enum2` bounded the search box with a float square root; a point whose value equals the bound exactly (n = 60) could be lost to rounding (`disc` slightly negative). At the first survey it showed as `split_reproduces_theta = false` at five small primes: **173, 191, 257, 431, 911** (one pair each, `theta mismatch at pair ...` in the survey logs). Fix: `disc = max(disc, 0.0)` (`sl_build.sage` last written 12:47:25; the survey folder's copy 12:47:56, byte-identical). The five were rerun with the fixed enumerator (`data/survey_after_fix_enumerator/sl_<p>.json`, all three checks True), and the 13 levels were rerun after the fix (their logs, 12:48 - 12:50, are the ones in `log.txt`). **The survey itself was not rerun:** 381 of the 503 primes were computed by the enumerator before the fix (log older than 12:47:56), 122 after; only the five above failed a check. **Kept, labelled:** `data/survey_build_logs.txt` (all 503 survey logs under headers, the five pre-fix logs marked), `data/survey_pre_fix_enumerator/sl_<p>.json` (the five buggy per-prime json), and the five buggy rows are still in `data/survey_a.jsonl` (`"split_reproduces_theta": false`). `survey_check.log` therefore says "all true at 498" of 503 (the rows as produced); at packaging the driver rerun at the five (JM 40) prints `hold` with all seven rule lines True (`data/rerun_driver_<p>/`). The closed forms c11, c14, c41 held at 503/503 on the rows as produced, including those five.
- **Rerun at packaging** (from the repository root, `SL_OUT` in scratch, load 7 - 8 on 15 cores, 4 - 6 s each): the driver `compute/sage/shell_lattice.sage` at p = 167 (JM 150), 1013 (JM 100), 5003 (JM 60): `sl_<p>.json` **byte-identical** to the agent's (`cmp`), logs equal after removing the time stamps except for the added rule lines; the rule (7 lines) prints `IDENTITIES (exact part) at p = <p>: hold` at all three; and at 173, 191, 257, 431, 911 (JM 40), where it also holds. The rule lines: the split reproduces Sage's theta series of all 9 L_ab to n = 60; the CM-plane part is 6 theta_eta; j integral; the zero modes c_{j,0} vanish (39 / 27 of them at 167 / 1013); every nonzero (j, m) has j, m values of the disc -108 forms and no (1,3), (3,1); 5 divides j*m to an even power at every entry (new at packaging); c11 = 4cos(pi b/27), c14 = 8cos(2 pi b/27), c41 = -c14/2 exactly in Q(zeta_54). New at packaging, not a rerun: `compute/sage/shell_lattice/sl_carrier_check.sage` (below, `data/carrier_check.log`). Not rerun: `sl_num.py` / `sl_num2.py` / `sl_verify_mp.py` / `sl_bound13.py` (they need the front_law rows and the sector-split rows, listed below), the survey, `sl_aggregate.sage`, `sl_galois.sage`, `sl_tables.py`.
- **Inputs read from outside this repository.** By saved scripts: `fl_common.py` and `fz_common.py` of the front_law scratch folder (byte-identical to `compute/sage/front_law/`; cmp at packaging), imported by absolute path; through `fl_common.load`: `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz` (read-only; not copied; sha256 e12c365c29b3dce6510aabf5976d611534798ede6d74398362ca5da9b9b5a532, d1d8de5c9e81c833a82dfb240395432e26abf2a9fffedeb044089f2a682501ad, 6ee88cc2cacf2fc2893118e34a0b02c799c8b5ea83839d0cdae7f1bf84b01e74), the `sector_split` scratch folder (`rows_167.npz` 464ec7916e0c1e45a585e1b85715df8f5201d000b8c69581ddbe2ed4ed493f4b, `rows_1013.npz` 9c07fcf80ab45edb298f0d308ebb114838d102755b88c047996b034a22994439) and the front_law scratch folder (`rows_10007.npz` e477878f25d636156de929cf2cdb904aa8a66ed882edd9b9285a760a2ea6c91f, `rows_100019.npz` dea42715cdc2aefb1d5d356c7a96054f15d5370118baf93cb71af4a44be2cc80; the sha256 match the front_law receipt's RUN.md); `sl_verify_mp.py` reads `main_5003.json` of the front_law scratch folder (= that receipt's `data/main_5003.json`, 724650de...). The lattice scripts read nothing outside the repository. Quoted by the agent and read by no script of this run: the thesis's Ch.4 section 4.5.2c ("Shell 1 | 4 = sigma_1 ... Shell 2 | 4 phi^2", as quoted in `compute/receipts/2026-10-26_front_law/THESIS_READ.md`) and script 70 (`thesis_final/16_riemann_hypothesis/sage/70_poisson_dual_is_fricke.sage`; the agent rebuilt its lattices from `BrandtModule`, it did not run it); LIVE_PROOF section 0.4 item 9 and the register's H80 (quoted in proposal.md).

## Run
- commands: as above; the order by file times: `proposal.md` 12:19; first `sl_build.sage` runs at 167, 1013, 5003 (12:22 - 12:23, the `QQ % 1` version); `sl_num.py` 12:24; `dbg.py` 12:25 (the bug found); `run_levels.sh` 12:27 (first pass over the 13 levels after the first fix); `sl_c11_survey.sage` 12:30 (survey_a, survey_b); `sl_num2.py` 12:40; `sl_aggregate.sage` 12:43; `sl_verify_mp.py` 12:44; `sl_survey_check.sage` 12:46; the enumerator fix 12:47 and the rerun at the five survey primes (`dbg173/`, 12:47); the final pass of the 13 levels 12:48 - 12:50; `sl_num2.py` at seven levels 12:50; survey_a done 12:57:56; `sl_tables.py` 12:58; `sl_bound13.py` 12:58; `sl_galois.sage` 12:59; `sl_wfixed.sage` 13:03; `tables.md` 13:04:26; RESULTS.md 13:04:41.
- levels (exact lattice build and table): 167, 1013, 5003, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019 (13; JM 150, 100, 60, 50, 40 ... as in `run_levels.sh`; p = 2 mod 3 all); numeric comparison with the measured edge at 167, 1013, 5003, 10007, 20021, 50021, 100019 (the seven levels with measured rows; the six 29xxx levels have no cached edge in this run); the survey: **503 primes p = 2 mod 3, 167 <= p < 20000** (JM 4: c11, c14, c41 and the three checks only), the holdout for the closed forms (none of them used to find the forms except 167, 1013, 5003).
- precision: the lattice part is exact (rationals, Q(zeta_3), Q(zeta_54) elements; Sage `BrandtModule`, `multiply_by_conjugate`, `theta_series_vector`, n <= 60); the enumeration box is bounded by float64 square roots (the fix keeps boundary points); the comparison with the measured edge is float64 (rows are integers stored as float64, `fl_common.g_edge`) except `sl_verify_mp.py` (mpmath dps 40, coefficients the exact cyclotomic c_jm evaluated in double).
- versions: the logs show none; at packaging SageMath 10.9, Python 3.14.3, numpy 2.4.4, mpmath 1.4.1.
- machine: Apple M5 Pro, 15 cores, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; shared).
- wall time: 45 min from proposal.md to RESULTS.md on the file times; "about 25 min of CPU on at most 2 workers" by the agent's count.
- repo commit at packaging: 2470a33afe701cfdd5617d5ffcea6edd7e28d52e (main, the base of branch exp/shell-lattice; the commit that adds this folder follows it). The run itself used no code of this repository (it imported the front_law helpers byte-identical to this repository's).
- log: `log.txt` (the agent's saved logs concatenated unchanged with headers); `data/survey_build_logs.txt` (the 503 survey logs).
- **Repairs and departures (the agent's text and the file times):** (1) the two bugs above; (2) the proposal's P1 pass line (1e-10 relative at 5003) is met at 5003 (8.3e-14), and the worst levels (50021 5.5e-10, 100019 2.5e-7) sit at the float floor of the measured g, as the agent says; (3) the proposal planned to "predict g at 5003 and compare with fl_odd's measured g_odd and the full g": done through `num2_<p>.json` (g_odd(2) and the full edge); (4) the proposal planned the six 29xxx levels "if the 5003 build is fast": built and checked exactly (T1) but not compared with a measured edge, so their signs are compared with the signs front_law recorded (`C(p)` sign column) only; (5) the survey and the Galois check were not in the proposal (added after the 13 levels passed); the closed forms were derived from the 13 levels, so the survey is the holdout for them.

## What was NOT done
- **No general closed form for c_jm.** Only c11, c14, c41 are written down (I3, I4); the general w_jm is the conjecture. The Galois covariance (I5) was checked in its place, at 12 levels against the 5003 table (j, m <= 28).
- **No D-row table.** The Fricke dual (D) side was not computed; "iota on the edge = S <-> D" rests on front_law's I1 and the Lean `fricke`.
- **No trivial-row table.** The trivial (photon) row's c11 = the eta row's c11 is argued from the weight-1 carrier (the diagonal pair at the W-fixed cell has weight zeta_3^0 = 1 for every character row), not computed; it matches front_law's 5-digit C_photon = C_eta.
- **The carrier cell is the W-fixed cell: read off, not derived** from Frob_p (checked at 13 of 13 levels; `data/carrier_check.log`).
- **No Lean was written or run.** The Lean candidates are in RESULTS.md (not nodes).
- Nothing here bears on the zeros of L(eta) or on RH.
- Not rerun at packaging: `sl_num.py`, `sl_num2.py`, `sl_verify_mp.py`, `sl_bound13.py` (need the front_law / sector-split rows), the survey (503 primes), `sl_aggregate.sage`, `sl_galois.sage`, `sl_wfixed.sage`, `sl_tables.py`.

## Files
All files kept in git are under 2 MB (the largest, `data/survey_build_logs.txt`, is 1.2 MB). Nothing in this receipt is a `.npz`; the `rows_<p>.npz` it reads are the front_law / sector-split / new-physics files named above, **not copied**. **Left out of git:** the 503 per-prime `sl_<p>.json` of the survey (5.9 MB in the agent's `survey_json/`, regenerable by `sl_c11_survey.sage`; the rows that matter are in `survey_a.jsonl` and `survey_b.jsonl`, and their logs in `data/survey_build_logs.txt`), the agent's `*.sage.py`, and `survey_a.err` / `survey_b.err` (empty).
Written at packaging (not the agent's): `data/rerun_driver_<p>/` (the driver's rule json and log at 167, 1013, 5003, 173, 191, 257, 431, 911), `data/carrier_check.log`, `data/survey_build_logs.txt` and `data/survey_pre_fix_enumerator/`, `data/survey_after_fix_enumerator/` (copies of the agent's files, relabelled by folder), and the code `compute/sage/shell_lattice.sage` and `compute/sage/shell_lattice/sl_carrier_check.sage`, `README.md`.

In git, folder files and data/ (sha256, taken at packaging; RUN.md itself is not listed; the packaging-written files are named above):
```
  958ddb2bdf5fda11e060312eedadd964e56602731600682a5d40145524845371  proposal.md
  1c53e121062dc2d64c466b8261138d24988b82be9c866969af740139997f9d73  tables.md
  0a4e71abe12f37bcd8daaee2f232607cc777e8726485b9506b6b0c18832c90af  log.txt
  d819924ed6781776a6c391985e0c260c1ed3d7b4b75b02364be06539d4660e70  RESULTS.md
  910a1917200fe017ae7413b7dcd1c7f5cd78326235b7c93f7e432256610fd3c0  data/aggregate.json
  528a40356d1f963d45d081cb25809da2d324980b667a31d10018fa562b8b9d69  data/bound13.json
  8e6f085d93ae667699ef5cd80e0bbed4f560a8f573e1ec9265b5df49f405dc1c  data/carrier_check.log
  521f6abf28d26b4a70005444326ca0b2f3979c51a9ac96535eefe99fa492e156  data/galois.json
  9a87356250c84f430b6d8024ee72c5ca48579d61656668036070eeab6dc314e2  data/num2_100019.json
  31a87ed136217379e7636d12c89aa26e1fba65ff04a49b011b6f9a3b39c7facf  data/num2_10007.json
  7d622d46ef8c7bfbd557146a15202f0a9135eca68913ef22f9012f365f78ddd7  data/num2_1013.json
  2e856e06df71a65c45a04e48bd27c4e0aff999ebd16140293d2044a64b3d2d0c  data/num2_167.json
  64c1723705bcd6636fa03653add0ae58b3516513c367d79a548996f8cdf25f9d  data/num2_20021.json
  94a0b0f48721e072a14c3631654ecf4910509c74ed500a599ffac9fed2f95c60  data/num2_50021.json
  b56e214215e1bb94032c3561083785d65a059cfcf8e4ac318524384b6e68a667  data/num2_5003.json
  c6ca8e89a021b88512db38c0aeacc44e18771baa9279e0a848f0cb916e434866  data/sl_100019.json
  8123c7928b3bf4a586d194ce8f7c2db6d06e2b7d6da54de65b29f6c4120ac6d4  data/sl_10007.json
  0281cad610917c02ccd1c3177c85738ed8a21a88c97440f57d9861676db61d0e  data/sl_1013.json
  570092bf88212000eb17e0259d2170ab888007d472e0eaac27d3e220d6a67bae  data/sl_167.json
  9b385fc04519785c8fb58efe6e3c139cfb95d423de5ad20c2d8e8dc8f14c66e5  data/sl_20021.json
  c0c23bedb6ab8d957df42f296cf60b49bca958b1faa93e5433c8e7538694d792  data/sl_29033.json
  eb96960284332ecfed56313ea24a58aa9bf55449c5e4df183ed2376d6bbdf3c0  data/sl_29123.json
  4d80e09a707521997a22240561d5df6f5591b8c13f3e414a56e14c3576a1f257  data/sl_29147.json
  88585b70929ef895bbff42eb8ec9e937511fb5611c6cd7f18ed973e9f8f1e588  data/sl_29201.json
  a6b2d706d2953a2d61ac1891fea9059352a8415e99057d079a851795d3d75f7e  data/sl_29231.json
  bb0d555c2ca43ffdcd4e170df356503be0409ab0ecc448ba5602e47f844f56b0  data/sl_29303.json
  6543a4021766e29b59c10fdcdfe2721bea853a21d2a835a667d3d9f7312437c5  data/sl_50021.json
  7d8006affb3a44069497986ef62c38d7068ad1b43046953516b21ebe4e4c3868  data/sl_5003.json
  3a19e55d10a0c6cdecd50a67d04e8c2f347c03d48ebaaea9d89ac5602ad50a43  data/survey_a.jsonl
  81537ccd088070f605f68fb608aef16a7de5716933756c83ce898805ba259cab  data/survey_b.jsonl
  512839bcb290657b84f8b7288608624b63ce840770da8db6db256855d0c055da  data/survey_build_logs.txt
  42a05142cd6e334605ed9f86e84024155ab62b656d7f487e2fa17310f8d3fd24  data/survey_check.json
  dcd43a2aa71acdac113fe64927c134815715f56aa677ebda558da577a5f4c1dd  data/verify_mp_5003.json
  90dedc2bce36c2b72584199af2574a0220e72f62c6948500a2018587cd9e4358  data/wfixed.log
  764857d09752a4a9b3703d87ba1a34b1bc27881d853f0a874de9141d1d0ff256  data/rerun_driver_1013/sl_build_1013.log
  eeaa596ebe153c6adf3362cbc05432b0175edf83d5cc30cac67f24cc3cfee7d4  data/rerun_driver_1013/sl_rule_1013.json
  a040e63ee0371c9932a2f2ba31e5ba51343f1d264d350db97126a26d3c5d318c  data/rerun_driver_167/sl_build_167.log
  3acd783eb0abf03f3b7907ef3781114dbefaa2e03bd4279e863602f6dc562221  data/rerun_driver_167/sl_rule_167.json
  0160966e989209b92867ecadccd9f0d8d1d4675db2fbe543cbb9faa7ea5ed4a8  data/rerun_driver_173/sl_build_173.log
  ac09ecd6390e89394d6aaabaa71052e4eb1064bf45b4454280597d8d315f06b6  data/rerun_driver_173/sl_rule_173.json
  9673266453fcff0b01a97625bc7e3dffe3b4ecf91b807d03791fe1256fc689b8  data/rerun_driver_191/sl_build_191.log
  8ac1d422be67291fad7503aa8c7fc7afe6889a316b28bc14781b27430538e090  data/rerun_driver_191/sl_rule_191.json
  2733fe9bf238060db691b7eb89cdb2edb346671d3cee65804b43e871c483ef1f  data/rerun_driver_257/sl_build_257.log
  e1f628bfbf0a3b9fa2e5f504b50078b93bd4772abcf3a24fc9a21d08433d8e1d  data/rerun_driver_257/sl_rule_257.json
  8c23ee0d2b581d22fcd9cb5b1b5722ebe59af8b31f10cfc6c60442875d95728c  data/rerun_driver_431/sl_build_431.log
  2df981a4eabdcbc602c41b1b107e38b5b82703186c311aebe8d590616b74a3fc  data/rerun_driver_431/sl_rule_431.json
  0154f0afc58bdff1205bbf6d2a573dd5ee3ecb04045a23b990199b6595348a05  data/rerun_driver_5003/sl_build_5003.log
  b87bd3bb1617f8373ea97b77cebcafcf0d1a3566630276dbbf239ee336584e48  data/rerun_driver_5003/sl_rule_5003.json
  6666bb20403ae103ff78cb7f3133621e3134b44093fb857ddfb0ea17450da84d  data/rerun_driver_911/sl_build_911.log
  330e658135b48617846e2ae9126c3852b40b3e10055a89c1284412da58c8160f  data/rerun_driver_911/sl_rule_911.json
  8ab395422ba0e500e436060e8163a2a397bf3ecb3cda9ac8310b81064c76032a  data/survey_after_fix_enumerator/sl_173.json
  38368f74210f520b1cc461074488002c997fd29ad824c697c3dbf536eb499368  data/survey_after_fix_enumerator/sl_191.json
  e9aa17f85c955067ab596cce5215be372ecb7657e88167fab62f8aa784680132  data/survey_after_fix_enumerator/sl_257.json
  3059502cad30f3c159ec941a3dc9deaec6cfa33f8b2dff99ad56010b22547536  data/survey_after_fix_enumerator/sl_431.json
  f32e1b6096e9cd87f84abd41e1e7de5f3ce5b640b7597b49594b8f1ef2285eab  data/survey_after_fix_enumerator/sl_911.json
  c04237c0767498c462b3bc6e4e7eb9cc917a319c4de1ada97694315b6847a6e9  data/survey_pre_fix_enumerator/sl_173.json
  0f370233728ad56c1b75434846644075eb10985e10abd0ecb363294b07b1db3e  data/survey_pre_fix_enumerator/sl_191.json
  61dbc51a374ddb90d8853b49537d6589750671504279d7f934b737721247c4ac  data/survey_pre_fix_enumerator/sl_257.json
  0e8f51aaca0d46c26b98cf3319593a1a00f5e295aa87cbb22ac67899f83b5f97  data/survey_pre_fix_enumerator/sl_431.json
  709b2dff43da5e57d649c2b73434664d1b6fb69ee88b58af9c15afa0f73685b6  data/survey_pre_fix_enumerator/sl_911.json
```

The agent's scripts (copied unchanged into `compute/sage/shell_lattice/`, byte-identical to the scratch copies) and the code written at packaging:
```
  778c39840fc726ff9bf30a6ad57af653b8a27c3f3130335298dc8153eebd5021  compute/sage/shell_lattice/dbg.py
  87354aa6fac915a455440f3d4cf3453b8550f2f7ac7585454749f3cebc1d7fb8  compute/sage/shell_lattice/run_levels.sh
  842ffb3391992d73a706aa22ee3225d02d56c431d897aa11326e293ea81c715d  compute/sage/shell_lattice/sl_aggregate.sage
  4bfe29954037079a69b279280ddad0415798c52714bf9bcb84e2c79bf49b1010  compute/sage/shell_lattice/sl_bound13.py
  6f0dbd008b265d2ef8be081e5959c8bd3c8e0a0a8bc91fa7114041603f2bed2b  compute/sage/shell_lattice/sl_build.sage
  d8805e020e631701c53c5c1135f83450e354750f1326feff428f856924911b68  compute/sage/shell_lattice/sl_c11_survey.sage
  d85f4902329cd5bcc95e2f0f4a068cae85f097c7a992fc7e91bafd1c64e3f51b  compute/sage/shell_lattice/sl_carrier_check.sage
  1fd9bf139d2a371e85f5e14aa1c1cdad79bc05ce950db9b93b084d7d9a9b0f8c  compute/sage/shell_lattice/sl_carrier_check.sage.py
  71c2058ad9c798a5ecc745fbd5857e41da86a8b105b9a8a4dc976b91a7922639  compute/sage/shell_lattice/sl_galois.sage
  b1302447956abb5acdaf151458e8a48fc816d5bf4c32b29d3571e22f6acfd233  compute/sage/shell_lattice/sl_num.py
  e4d9c190812fc5e6edbe586ba85791f8e9151e5ba0496608f226219be4f84524  compute/sage/shell_lattice/sl_num2.py
  afa85b2e9882561bb8999333750d8d78f43c795a8ce34b834bb37fb5e64052a0  compute/sage/shell_lattice/sl_survey_check.sage
  e77a438cfbb6c66cb309ac19a8b629f22344c328feb8d3c6f5f487131aa24616  compute/sage/shell_lattice/sl_tables.py
  70f63b36dbafeb7f9b59fd55a803f150e63167356921c23e82cb5a97768b7c4b  compute/sage/shell_lattice/sl_verify_mp.py
  42a1502af9e1f621f925bfdd1f122f3bd73af2bf89f422251897c36215a3b7f4  compute/sage/shell_lattice/sl_wfixed.sage
  6b941b6b78d37ce1b5407a960612edccaccb04367e4b06fddde1e3d6706bed0a  compute/sage/shell_lattice.sage   (the driver; new at packaging)
```
