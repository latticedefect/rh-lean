# dual_remainder — 2026-10-25

## Proposal
- QUESTION: Is the dual remainder R_level of the eta level's own explicit formula (level_explicit section B: second comb copy and Gamma-shift), as a window form on the thesis (M = 6) and cosine (M = 16) spans at p = 5003 (N = 46), positive semidefinite, so that the level's full window form Q_level = Q_eta + R_level has kappa = 0 (LIVE_PROOF 7.13 last paragraph / 7.14 'The one connection not established', dual-side form)?
- HYPOTHESIS: The dual remainder's contribution is the conductor shift plus a remainder positive on every window, uniformly in the level: kappa(R_level) = 0 and lambda_min(R_level) >= 0, inertia(Q_level) = inertia(Q_eta) = (M, 0, 0), kappa(Q_level) = 0, ||R_level|| bounded in p.
- REFUTES: Refuted as stated (NEG) if at any N, on either span, lambda_min(R_level) < 0 beyond the error bar (kappa(R_level) >= 1), in particular if kappa(Q_level) >= 1; one level refutes 'uniformly in p'. Consistent (not proved) if R_level is PSD at all three levels. TEST if the two evaluations disagree beyond their error bars or the binned dual cannot be converged.
- NODES: (none)

The full proposal, written before any run, is `proposal.md` in this folder (levels p = 5003, 20021, 50021 were proposed; only 5003 was completed, see RESULTS.md section 5).
**Pairing correction (stated in proposal.md section 1 before the run, because the brief's version differed):** at centre 1/2 the window formula is bilinear, Q_level(g_k, g_l) = sum over every zero rho of Lambda_S of ghat_k(gamma_rho) ghat_l(gamma_rho), gamma_rho = -i(rho - 1/2). Written sesquilinearly the partner of rho is rho* = 1 - conj(rho) (reflection across Re s = 1/2), not the functional-equation partner 2 - conj(rho); the latter maps Z(Lambda_S) to Z(Lambda_D) and does not enter.

## How this receipt came to be (read first)
- The run happened on 2026-10-25 in a scratch folder (`exp_dual_remainder/` of a Claude Code session scratchpad), executed by an Opus agent. It was **packaged here without rerunning anything**: the data files, logs and RESULTS.md are the agent's, copied as they were (RESULTS.md verbatim; log.txt is the saved logs concatenated with headers).
- The command lines were **not recorded**. Those in log.txt's section headers and in the table below are reconstructed from each log's first line, the scripts' argument order and the output file names. `compute/sage/dual_remainder.py` is a driver written at packaging from the same information; it has been syntax-checked only, never executed. The scripts it calls, `compute/sage/dual_remainder/dr_*.py`, are the agent's, byte-identical to the scratch copies (they hard-code absolute input paths, see "Inputs").
- Not saved by the run: the stdout of `dr_strip.py`, `dr_zweights.py`, `dr_profile.py` and `dr_zeroside.py`. Their numbers (strip-zero part at all three levels, single-zero weights, truncation profile) exist only in RESULTS.md sections 3 and 4.
- The merge of the three far-zero searches into `farzeros_5003_all.json` was done inline; no script was saved (the driver reconstructs it). The file's `sources` field names its parts.

## Run
- stages, in the order of the run (reconstructed commands; cwd = the scratch folder, all `sage -python`):
  1. `dr_farzeros.py 5003 5 20 1200` -> farzeros_5003_5_20_1200.json (23 zeros; 474 s)
  2. `dr_test.py` (defaults N=46, a=1.2, MF2=17) -> test_synthetic.log (about 2.5 min)
  3. `dr_farzeros.py 5003 20 32 1200` -> farzeros_5003_20_32_1200.json (none); `dr_farzeros.py 5003 15 32 3500 0.1 1199.95` -> farzeros_5003_15_32_3500_from1199.95.json (11 zeros; 61 s); inline merge -> farzeros_5003_all.json (34 zeros)
  4. `dr_zeroside.py 5003 farzeros_5003_5_20_1200.json` and `dr_zeroside.py 5003 farzeros_5003_all.json` -> zeroside_5003_*.json (about 3 min)
  5. `dr_forms.py 5003 19 400 17,18,19 350` -> forms_5003_19.json, forms_5003_19.log (corrected code; 604 s wall, 6.8 GB peak; `/usr/bin/time -l` output at the end of the log)
  6. `dr_check5.py forms_5003_19.json farzeros_5003_all.json 5 3500` -> check5_5003.json (88 s)
  7. `dr_analyse.py forms_5003_19.json zeroside_5003_farzeros_5003_all.json` -> analyse_5003_19.txt, summary_5003.json
  8. `dr_strip.py` (forms of the three levels; 20021 and 50021 from `quarantined/`), `dr_zweights.py`, `dr_profile.py` -> numbers in RESULTS.md only
- parameters: p = 5003, N = 46, N0 = 47, D = -108, eta row; L = log N = 3.8286413964; fine grid 2^19 (Delta = 7.3e-6), binnings 2^17, 2^18, 2^19; arb precision 400 bits (formal log of 1 + R; largest relative ball radius 5e-113); fixed point 350 bits for the correlations (from RESULTS.md section 2; not printed by the script); contour shift to Re w = 5, tau <= 3500; far-zero searches Re w in [5,20] x Im <= 1200, [20,32] x Im <= 1200, [15,32] x Im in (1199.95, 3500], cell H = 0.1; spans thesis (M = 6) and cosine (M = 16); inertia tolerance 10x the larger of the quadrature floor and the eigenvalue shift between binnings 2^18 and 2^19.
- versions: **the logs do not show any**. At packaging the machine has SageMath 10.9 (2026-05-04), its Python 3.14.3, numpy 2.4.4, mpmath 1.4.1; that these are the versions the run used is an assumption, not a record. Arithmetic: MPFR/arb (FLINT) balls through Sage, mpmath at 50 digits in dr_analyse.py, float64 in dr_check5.py.
- machine: Apple M5 Pro, 48 GB, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; the run's own machine is not logged. The jobs ran at nice 5, about 50 % of one core each, per RESULTS.md).
- wall time: the agent reports about 1 h 40 min of compute in total (RESULTS.md section 8), over its 90-minute budget because of the constant-term bug (below). Per job: corrected 5003 forms run 604 s; void runs 585 s, 1063 s, 1109 s; far-zero searches 474 s, 61 s, 4 s; contour check 88 s; synthetic test about 2.5 min; zero-side matrices about 3 min.
- repo commit at packaging: 02e189d893a59339813b277a23b1ee8e53cea9d8 (main, the base of branch exp/dual-remainder; the commit that adds this folder follows it). The run itself used no code of this repository.
- log: log.txt

## Inputs (read-only, not in this folder)
- `/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz` (S, D coefficient arrays of the eta level; **outside this repository**, the intake copy has no npz; sha256 not recorded by the run, so this receipt cannot be reproduced from the repository alone).
- `intake/raw/research/sage_2026-10-24/forward_zeros/zeros_<p>.json` (strip zeros), `.../level_explicit/dual_<p>.json` (the record's far-zero list), `.../joint_weil/lfun_zeros.json` (L(eta) zeros), `.../pontryagin_index/mp_window_<N>.json` (60-digit Q_eta spectra for the machinery check): these are in the repository (intake/).

## Quarantined runs
`quarantined/` (copied whole, 15 files, 5.1 MB; NOTE.md is the agent's): the first full runs at all three levels (p = 5003 at 2^14 and 2^19, 20021 and 50021 at 2^19), which binned n = N0 on top of the constant term and so took the formal log of 2 + R instead of 1 + R (the logs show |ell_0| = log 2). The contour-shift check caught it (2.9e11 against 3 for the (0,0) entry). **Void for comb_D^rem, Q_level, R_level.** The pieces that do not involve the dual are valid and are used: A0, arch_108, comb_eta1, Gamma, M0, Zstrip, Zfar, Zeta, hence Q_eta, Gamma_corr and the strip-zero comparison at 20021 and 50021 (RESULTS.md section 4, "Strip-zero part alone"; dr_strip.py reads quarantined/forms_20021_19.json and forms_50021_19.json). Nothing in `quarantined/` supports the verdict.

## Files
All files are under 2 MB; none excluded. sha256 (`shasum -a 256`, taken at packaging):

```
24f8cc6d1ea9b07ac2345515d5f4c3fa07e4540cdbcd90bae76aec0a418e3dec  forms_5003_19.json
ab8ec5402ed2aaaff57487dbec125b1c3cd478775d9d399019bdb1072e140844  summary_5003.json
15df90dcc4c7434b7cf85ea2d5a5bae0ea1f7ac4fed9a19b6df3ac5129e015b0  check5_5003.json
660b7e9109caf3e97ccdd5de22f01b9736332b7c562a4bd9e5f57c4ca1fc70cc  farzeros_5003_15_32_3500_from1199.95.json
b85e6264f732332754a9ea8cc7ddc87b6cb58abb35cdc725e6fd85f8c494f38d  farzeros_5003_20_32_1200.json
0802cd3fc772752c5f9cb72623c50d99d70e0fe1c2be6edb2f36ea4d5e04398e  farzeros_5003_5_20_1200.json
f8fb83ddca091135fc1313266d67e212ca8ae7a387a75d2fad4e55ce0c580ff8  farzeros_5003_all.json
eeee678e8f855cd075cc34413e0fa3b601744c680221321abb775d7a434cfc35  zeroside_5003_farzeros_5003_5_20_1200.json
ec6e489667f0eb5ba97a4c53293d647033e6c9e5a9316efdd398b1dfaf331143  zeroside_5003_farzeros_5003_all.json
8dcff1c883f70803e27c57d2a71eb58aab59a16b5b8397cffeb65cd4ace7c95a  analyse_5003_19.txt
b799db11ffef49dc8be21246726cb0dde086380272c4c3460393aff9346802ae  proposal.md
```

quarantined/ (void runs):
```
6808a07efe3886dd20f5e64341fcc3208a976ff31d792d0a61738f4a03cb5fd7  NOTE.md
0d53be7657eb5def47c80a235a4ef0b1e8ab537592b2590e3ad42f6402ab4015  analyse_20021_19.txt
2ce089d110f03f13f7aa561e6446e3d5bec6591b9629d0758ef7dd283e6e0515  analyse_50021_19.txt
1382dbcb08817d3402bb6d2b3f95696df4fff6f6f14c31bda01cc0f3497ee49b  analyse_5003_19.txt
f90af15c8490bde808e2d3b68b3451c0e7c9a10ea9312cca2ff85f93fc38d346  forms_20021_19.json
4024600106b151032c43efcb6102a05aacbf48dea43330933dd788668040790c  forms_20021_19.log
29fcec762a1dbdd2c9502a14e5a277c4f5dbea6db2679dee9a7e4abb2a92b267  forms_50021_19.json
11b266b81fb1374f21d5cfd054cc8db5855650fefb534049ebe610511c0cc9cc  forms_50021_19.log
fd022326db83cd4f00522d5dab9d4024738dd0cc67785b88e699629a94b9aad7  forms_5003_14.json
ad9694152bb8f4dc031b3b52c8c7cd04f77c10b351507b6e1da86505b856f885  forms_5003_19.json
d2161782799249d2ee9aa2b86f654446e01f31bccc54db9fdf8a403ed2361462  forms_5003_19.log
b3dc97a8baa3e74656a4790cee8938c85c08336dc1691603f5f9aeb731ae3d40  summary_20021.json
ef76f98d5651897b8c1ae317976ea49056122b9047fa939209c715bb1180eb10  summary_50021.json
eb6b37acc8e3c78dfbfdeb0d884bd7d8a15edb9bb2c843cfc9866963b4b9dd8f  summary_5003.json
99742e52ee363fd189eae5b02cc956014183a2a03d8a7c5a5d563558f242c06f  test_5003_14.log
```

The agent's scripts, compute/sage/dual_remainder/ (byte-identical to the scratch copies):
```
2c95d18f40bf13e143cadee5394643d1e5bd87ca8b46a971959394b357d4e18a  dr_analyse.py
37c1188d9a7a3e701246793ae030e4ab768537fb8e706deb3694f9248d79e974  dr_check5.py
ad2b4c3570561b28ce9d6bdf9353d84c1583388dc77fc71844ce8284801d324a  dr_farzeros.py
5b8da37900768b13c9098ad434e7658e75be139d327a166ee8117e6f9947523f  dr_forms.py
edb493f76256c3287c614161bb08fd9cc714974171bc7d51219eb92c8b4e795d  dr_profile.py
2cce2fdbf2c49283cf7e76c6068de8df7ce2b399cccab8430d3e0f80a187afe5  dr_strip.py
505b0bc9884896d5d410875e904a39162566eb45df6bffa99bc0580ceb5871c8  dr_test.py
9bd3d09763b152579616aaed31e99d033101f9ac75da0001543de22772b7e6d0  dr_zeroside.py
8a4b4f7a98361878c369b1c5df5118126b7b40be6d1a071aef38627b5304e2f0  dr_zweights.py
eb73c5945d9b66bb86cc55546ea3adfb35693dd9bfbbe11e353e79d9cf08b031  t_arb.sage
```
