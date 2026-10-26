# sector_split -- 2026-10-26

## Proposal
- QUESTION: Split the eta row of the Brandt level p (p = 2 mod 3, CM disc -108, window N = p/108) by the Fricke involution W = B(p) into its two root-number sectors S+-(n) = <x+-, B(n) x+->, x+- = (1 +- W)x_eta/2 (so S = S+ + S-, D = S+ - S-), and ask for each sector: where are its zeros (do the 'colour-balanced' halves each carry L(eta)'s zeros at 1/2 + i gamma_eta, hints H14 / H10 / H6), do the two sectors interlace on the level's line (Hermite-Biehler, H2), what does the squeezed Moebius-inverse signal of each sector do (H31 / H7), is 'a positive combination with one root number is Davenport-Heilbronn above the front' (H42, LIVE_PROOF 0.4 item 3) true of the sectors, and which of this is specific to the CM row (random photon-free controls)? Levels 167, 1013 (exact + theta rows built here), 5003, 20021, 50021 (rows read from new-physics).
- HYPOTHESIS: Part 0, the identity (the orchestrator's derivation, to be checked): S(n) = sum_f w_f lambda_f(n), w_f >= 0, Eisenstein weight 0, sum w_f = 6; D(n) = sum_f w_f a_f^W lambda_f(n); the sectors' completed functions satisfy Lambda+-(2 - s) = eps+- Lambda+-(s) exactly; S+ = S- = 3a_eta for n < N+1, equal mass 3 / 3. The orchestrator wrote eps_f = -a_f^W; the pre-run prior (proposal.md) was a_f^W = +eps_f, so Lambda_S(s) = +Lambda_D(2 - s) with D as Sage stores it and the Lean '-' is D_Lean = -D. On Re s = 1: Lambda+ = Re Lambda_S and Lambda- = i Im Lambda_S. (A) each sector has the conductor-p zero count, all zeros on Re s = 1, pinned to the phase of 6 Gamma(1+it)(sqrt p/2pi)^(1+it) L(eta, 1+it) (zeros of its real / imaginary part), not to L(eta)'s zeros 1/2 + i gamma_eta; the eps = -1 sector carries the forced central zero. (B) the sectors interlace on Re s = 1 at 5003, 20021, 50021 (reproducing forward_zeros T5); open at 1013; fails iff a zero of Lambda_S lies right of Re s = 1; no failure at the collided pairs (they belong to Xi_p). (C) both sectors' squeezed signals equal the row's and 1/L(eta)'s inside the window and climb at one rate (0.26 -> 0.47). (D) the trivial row P_0 is W-fixed: one sector, Lambda- = 0, all zeros on the line; a random photon-free vector has sector zeros on Re s = 1 too, but its Lambda_S has zeros on both sides of Re s = 1 and interlacing fails (no pinning, no HB).
- REFUTES: Under the hints read literally ('each colour has L(eta)'s low zeros', zeros moving to 1/2): sector zeros near 1/2 + i gamma_eta, refuted if the sectors' zeros are on Re s = 1 at conductor-p density; the derivation itself is refuted by a sector zero off Re s = 1 inside 0 < Re s < 2 or a count off the conductor-p count by more than the S(T) scale. (B): 'failure exactly at the collided pairs' is refuted if interlacing holds there. (C): 'same rate' is refuted if the sector exponents differ by more than the T-median scatter (+-0.03) at N >= 46. (D): 'HB is produced by the window' is refuted if random photon-free controls interlace too. Part 0: a Q-irreducible Hecke factor on which W is not +-1 (assert), W not self-adjoint, W^2 != 1, W B(q) != B(q) W, or W-eigenvalue and Sage's Atkin-Lehner / T_p eigenvalue not matching in either sign convention.
- NODES: (none)

The full proposal, written before any run (`proposal.md` mtime 2026-10-26 08:36 EDT; the first script run is `ss_exact.sage` at 08:40), is `proposal.md` in this folder (the agent's, copied as it was); the block above is the condensation at the top of `compute/sage/sector_split.sage`.
Register: `dag/plans/2026-10-26_hints_register.md` H14, H10, H6, H31, H7, H42, H2 (with H5, H35, H58); LIVE_PROOF.md section 0.4 item 3 (Gross-Waldspurger, "the Davenport-Heilbronn shape"), section 0.5.

## How this receipt came to be (read first)
- The run happened on 2026-10-26 (scratch files timestamped 08:36 to 09:17, about 40 minutes of compute on a shared machine at load about 50, by the agent's count), executed by an Opus agent in a scratch folder outside this repository (`.../scratchpad/exp_sector_split/`), by hand, script by script. The data (json), logs, proposal.md, tables.md and the numbers of RESULTS.md are the agent's. **Only part 0, the exact identity, was rerun at packaging** (below); parts (A) to (D) were packaged without rerunning anything.
- **The agent recorded no command lines and no version.** The commands below are reconstructed from each script's `Usage:` line, the log headers, the json parameters and the file timestamps; arguments not recoverable are said so (NCPU everywhere). Sage: the agent's text names Sage 10.9; the machine at packaging has SageMath 10.9 (2026-05-04), that this is the version the run used is an assumption, not a record.
- `compute/sage/sector_split.sage` is the agent's `ss_exact.sage` with four edits (paths, output folder, log tee, a verdict rule for this part; listed at the top of the file). The rest of the agent's scripts are copied **unchanged** into `compute/sage/sector_split/` (sha256 below; `README.md` there gives the run order and the inputs). The `fz_common.py` there is the agent's copy of `forward_zeros`' shared quadrature code from new-physics (code, not data).
- **Part 0 was rerun at packaging** from the repository root, output to a scratch folder (`SS_OUT`): `sage sector_split.sage 167 4 16000 61` (15 s) and `sage sector_split.sage 1013 4 16000 31` (28 s). Result: `ss_exact_<p>.json` equal to the agent's except `seconds`; the log equal except timings and one added last line (`IDENTITY (part 0) ... holds ; sign W = a_p = -w_p = +eps_f: True ; trivial row weight on W=-1 forms: 0`); `rows_167.npz` sha256 `464ec7916e0c1e45a585e1b85715df8f5201d000b8c69581ddbe2ed4ed493f4b` and `rows_1013.npz` sha256 `9c07fcf80ab45edb298f0d308ebb114838d102755b88c047996b034a22994439`, **byte-identical** to the agent's. The files in this folder are the agent's (the rerun's output stayed in scratch).
- **Inputs read from outside this repository (new-physics, read-only, NOT copied):** the rows of the three large levels, `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz`, `.../rows_20021.npz`, `.../rows_50021.npz` (the repository copy of `brandt_rows/` has no npz; these are the paths written in `ss_zeros.py`, `ss_signal.py`, `ss_eigen.py` (5003 only), `ss_qrcheck.py` (5003, 20021)). Keys used: `G[1][1]` (the eta row), `D_f<c>_r1` with the Frobenius-fixed cell c = 0, 2, 2, `aeta`, `window`, `NMAX`. The Brandt level caches `level_<p>.npz` (167, 1013, 5003; keys `u`, `CM`, `Wperm`, `B<q>`) were read from the hecke_generator scratch folder (`../exp_hecke_generator/`; not in git, see the hecke_generator receipt's RUN.md; regenerable with `compute/sage/hecke_generator/build_level.sage`); the `level_<p>.json` used by part 0 are in `compute/receipts/2026-10-26_hecke_generator/` and were checked byte-identical to the scratch copies.

## Run
- commands (reconstructed; cwd = the scratch folder `exp_sector_split/`, level caches in the sibling `exp_hecke_generator/`; order of the file timestamps, 08:40 to 09:14):
  1. `sage ss_exact.sage 167 NCPU 16000 61` (71 s by the agent; the json says 57.8 s) and `sage ss_exact.sage 1013 NCPU 16000 31` (59 s) -> `ss_exact_<p>.log/.json`, `rows_<p>.npz`. Hecke matrices for q <= 61 (167) and q <= 31 (1013); theta series of 36 and 66 class pairs to n = 16000.
  2. `sage ss_leta.sage` (6 s) -> `leta.npz`, `leta.log`: L(eta, s) = zeta_K / zeta, K = Q(2^(1/3)), by PARI `lfundiv` (conductor 108), values on Re s = 1, t in [0, 40.6] step 0.001, zeros gamma <= 41 (42 found).
  3. `sage -python ss_signal.py p` for p = 1013, 5003, 20021, 50021, 167 (seconds each) -> `signal_<p>.json/.log` (part C).
  4. `sage -python ss_zeros.py p [objects]` for p = 1013, 167 (several invocations each), 5003, 20021, 50021 -> `zeros_<p>.json/.log` (parts A, B; seconds from the logs: 167 about 200 s, 1013 about 420 s, 5003 275 s, 20021 509 s, 50021 689 s).
  5. `sage ss_control.sage 1013 NCPU 4000 6`, `sage ss_control.sage 5003 NCPU 8000 3` -> `ctrl_<p>.npz/.json/.log`; `sage -python ss_ctrl_zeros.py 5003`, `... 1013` (135 s, 215 s) -> `ctrlz_<p>.json/.log` (part D).
  6. `sage -python ss_eigen.py p` for p = 167, 1013, 5003 -> `eigen_<p>.json/.log`.
  7. `sage -python ss_front.py` -> `front.json/.log`; `sage -python ss_sigzero.py` -> `sigzero.log`; `sage -python ss_tables.py > tables.md`; `sage -python ss_qrcheck.py` (about 8 min of wall clock by the timestamps; the agent says about 4 min) -> `qrcheck.log`.
- levels: p = 167, 1013, 5003, 20021, 50021 (p = 2 mod 3, CM disc -108, windows N = 1, 9, 46, 185, 463). Rows: 167, 1013 built here (theta series to n = 16000); 5003 (NMAX 7560), 20021 (34275), 50021 (214419) read from new-physics. W: `hecke_matrix(p)` at 167, 1013; the cached left-order pairing at 5003; the Frobenius-fixed cell of `rows_afe.sage` (FIXCELL 2, 2) at 20021, 50021, validated by the sectors' functional equations.
- precision: part 0 exact (Q, Q(omega), Sage); the sector functional-equation signs by mpmath (dps 30 + height, A = 1 against A = 1.3); the grids and zero lists by the float64 rotated-split quadrature (`fz_common.QR`), checked against the mpmath incomplete-Gamma split to <= 2.5e-13 at 6 points per sector (p = 1013, 5003, 20021); L(eta) by PARI at 38 digits.
- versions: **the logs show none** (see above).
- machine: Apple M-series, macOS (Darwin 25.5.0, arm64), a shared machine at load about 50 (the agent's count), the same machine as packaging.
- wall time: about 40 min of compute in total by the agent's RESULTS.md section 6 (per script there); the agent's session ran 08:36 to 09:17.
- repo commit at packaging: 84506abf5b1d99f1cd965586b02a5f868d86e937 (main, the base of branch exp/sector-split; the commit that adds this folder follows it). The run itself used no code of this repository except `level_<p>.json` (hecke_generator receipt) through the packaged driver.
- log: log.txt (the agent's saved logs concatenated unchanged with headers)

## What was NOT done
- **No Sage modular-symbols match at p >= 5003** (`ModularSymbols` too large): the identity "W = a_p = -w_p on every newform factor" is exact at 167 and 1013 (2 factors each) and, at 5003, checked on the numerical eigenbasis (float64, q <= 43) only through the sector rows (2.7e-12 on 1936 smooth n <= 7560); at 20021 and 50021 only through the measured sector functional-equation signs.
- **Controls stop at 5003**: no W is cached at 20021 and the agent did not rebuild it, so no control vector exists at 20021 or 50021. The controls are few (17 distinct vectors on 11 supports); "4 of 7 supports fail at 1013" is a count, not a rate.
- Heights <= 40 only. No Xi_p evaluated (the collided pairs of 5003 and 20021 are taken from `PHOTON_RESULTS.md`).
- The Gross weights w_f were not compared with L(f x theta_eta, 1)/<f, f> (the central-value identity of H42 / 0.4 item 3 is untested); the 10-18 measurement at p = 197 was not reproduced; the hints C5(b) (distribution of the terms of Sum_f w_f L(f, rho) at the off-line strip zeros) was not run.
- Part 0 of the driver was rerun at packaging; parts (A)-(D) were not.

## Files
All files kept in git are under 2 MB. **Left out of git** (the first five are `.npz`, ignored by `.gitignore` line `compute/receipts/**/*.npz`; each is below 2 MB but is a regenerable cache or row file, not an output of the run):
- `rows_167.npz` (1,154,962 bytes) sha256 `464ec7916e0c1e45a585e1b85715df8f5201d000b8c69581ddbe2ed4ed493f4b` and `rows_1013.npz` (1,154,962 bytes) sha256 `9c07fcf80ab45edb298f0d308ebb114838d102755b88c047996b034a22994439`: rows S, D, S+, S-, 3 a_eta, control and trivial row to n = 16000; regenerated byte-identically by `sage compute/sage/sector_split.sage <p> NCPU 16000 <QV>` (verified at packaging).
- `leta.npz` (985,742 bytes) sha256 `f1951364fa1541ddfce2e749c8165658cdee2d93a348fc4184b83dc29877af9e`: L(eta) on Re s = 1 and its zeros; regenerate with `ss_leta.sage`.
- `ctrl_1013.npz` (774,166 bytes) sha256 `4e6129ebc34340fd2b8a56a6945bb082e89d4d9e4151bb1114cb0a5cee179331` and `ctrl_5003.npz` (771,094 bytes) sha256 `906bbb1598701af478a0d4b2122b2ae87fe641c3624afa83d513ef5edd57c55a`: the control rows; regenerate with `ss_control.sage` (rng seed 20261026 + p).
- `run_z167.out`, `run_z167b.out`, `run_z1013b.out`, `run_z1013c.out` are included in `log.txt` (they hold lines the append-mode `zeros_<p>.log` lacks); `run_z5003.out`, `run_z20021.out`, `run_z50021.out`, `run_cz5003.out`, `run_cz1013.out` are byte-identical to their `.log` and are not repeated.
- the agent's scratch `__pycache__`/`.sage.py` files (none were present in the folder), and the new-physics rows (read only).

In git: RESULTS.md (verdict, packaging notes, then the agent's report and `tables.md` verbatim), proposal.md, tables.md, log.txt, data/*.json (20 files), and the code: compute/sage/sector_split.sage (driver, part 0) and compute/sage/sector_split/ (parts A-D, README.md).

sha256 (`shasum -a 256`, taken at packaging):

```
  09ee081bd4fd7c841ed8b1121612f562466a7c8d4f7c031f62013d8eaab6675b  proposal.md
  29722ae3e1d3e245b113502a197b77ad208c8bba1870a3e7cda0ff1b6d24e0dd  tables.md
  53f2c04c8078b6002c852673c9be4a1f40588dcc4a2400d48d533ddf256af24d  data/ctrl_1013.json
  61d043719aec213ad1274703136180e85f1409ea2d14c271b4f3a1abeca91d8d  data/ctrl_5003.json
  507a90cc6e057a8aafc0416e3f16b89c78a101c9aefafd440f0ba0a7ae39a63f  data/ctrlz_1013.json
  41df522efffda7e837efaaa5b8bac17ab6e566bbf51906b827fc728d0eb33e75  data/ctrlz_5003.json
  8876232efdd3f59f4146edc7e1e82021d37fb6a5dd9542085b2db4fde252737d  data/eigen_1013.json
  c4785128dd2a4f3522966903093339c95c0219d8ab43d8d41d1272ec83c5f53c  data/eigen_167.json
  19c6a2a69a1ef56a0379c64d479072d7163abbe0335b8c09e70960d9c079316a  data/eigen_5003.json
  f581d9971489e96ad9e2dc67b5cf6aac96e84e78cd29ea17ec01af351d5c17f9  data/front.json
  08b1d8ba8e692a4c34f3242bd651e300c0d3265605b801e7069607b56e851f24  data/signal_1013.json
  197025ff7190953b1dba79a121af7e054f8b2ed31a6ff3baa8f7559cb8f4069a  data/signal_167.json
  0cffe5e13ae24f424cc0ff2d2e92011fd3f4600c1f75935f018789701c70a7f6  data/signal_20021.json
  e4c6c526293368c0c6982b4183df0ae94dada0284e6fdd9944de3fe243a76e37  data/signal_50021.json
  2a071b4ffbb7140351fb1822b7666be01897f4411c016f72c207c22a93ab3e59  data/signal_5003.json
  9d322c8ce178066ba69df119a4b69b1eec8567a71956513f7527c36a9ce1354d  data/ss_exact_1013.json
  bcd988c7c20cb16b51bd678e571d1e352895cb65f45ec314cb5dafad45160b6b  data/ss_exact_167.json
  e5d43970c9b4ad19f7bae4340d3c2be63559de70c3dcd3f6eab7c9f11c538407  data/zeros_1013.json
  cdf4afe6740f7b145b92c899debdc7839ea68f6c14482f4c1361e849e5ca2e99  data/zeros_167.json
  36527e1ebb1dda3a2c9d38f0f44048dba3841a79f3e5b6f4e7144d9dd4556fd3  data/zeros_20021.json
  0411c4ea0e5889dd15a764d8b2dbce1237d7e8db0ecb18c64ce1d9038a9ea106  data/zeros_50021.json
  1aef5f5eba429914ec8f501561424a7294d206185c94b5071ede9bcbb78d9e51  data/zeros_5003.json
```

The agent's scripts, compute/sage/sector_split/ (byte-identical to the scratch copies, `cmp` at packaging) and the original `ss_exact.sage` (body of the driver):
```
  7632ae8689e72b7ba4f0449388593e785920739053ccf282d46378a685f7fa91  fz_common.py
  ddb638ae8ce07949af77e0e013314eb8e8e8edf17ae901ae4917fcdfaa694160  ss_control.sage
  c2b7018cd2023f8782e3c99ea011d575f951bbe46e92cc71d2252a65c4e692c0  ss_ctrl_zeros.py
  3e397dd78b58906054aabe169a863a012e4622f96be6381ab62759529517a11c  ss_eigen.py
  5137bc67bb14b7981d5893bebf1c5b286a5347fb085a64b159b3b84b384bdb8d  ss_front.py
  4328d3adba06826c9810a4bf2e2f1959379a722ba197f086b85844363580ded7  ss_leta.sage
  01819132984db6c6abbe31ca24b1f671d48e6fb8c2ea066e437926a094034384  ss_qrcheck.py
  01706a11472d5253b5b0eaeec8f364db6421b33cd05d9e40bf28a065fab950c0  ss_signal.py
  d2678637349323777ca44e6dd1035c8400e2b529b1362364f50073026f33fdbf  ss_sigzero.py
  29c696f3020e41e26f6a2f40571b862588d030879399db8c3fa76f7051800f57  ss_tables.py
  d15ed100f95228430157de27bbc0829f3edc8f76e51f0bbc3671c28615fc16c3  ss_zeros.py
  c231cbc4daf5f85ddcdd8f2d87b3f815dc7c2429a9588d113f8359e67b8a3d88  ../sector_split.sage (the driver, written at packaging; its README.md in this folder is also written at packaging, not the agent's)
  43b8639afbd2d69aeea815e76e1c7355f151191247954e9142c6565f9c8ab5ef  ss_exact.sage (scratch only; edited into compute/sage/sector_split.sage)
```
