# kappa_resonance -- 2026-10-26

## Proposal
- QUESTION: As the window length L grows continuously (L in [0.5, 7.0], step 0.005, fixed-shape 16-cosine spans rescaled with L), where do the generalized eigenvalues of the pole-free window form Q = arch - comb come closest to zero for zeta (second eigenvalue; the first is the pole), L(eta) (first eigenvalue) and Davenport-Heilbronn (control; off-line pairs at 85.70 and 114.16)? Are those near-degeneracies at the resonances L = log(prime power) entering the comb ('primes are resonances', hint H16), does kappa change anywhere ('kappa is conserved ... a zero-energy resonance', H15), and is the single negative square the pole's mirror mode at every L ('it's the photon, perfectly colour balanced', H14)? (hints register C1)
- HYPOTHESIS: Tom's reading (LIVE_PROOF 7.12.6): for zeta and L(eta) kappa stays 1 and 0 at every L, and the local minima of the near-zero eigenvalue sit at L = log(prime power); for DH kappa changes exactly once per off-line pair, through an eigenvalue passing through zero, at an L consistent with dh_control's reach bracket (85.7 in (3.83, 4.61), 114.16 in (4.61, 5.22)); the negative eigenvector of zeta is the mirror mode cosh(u/2) at every L.
- REFUTES: Near-degeneracy features (minima of the near-zero eigenvalue, avoided crossings, steepest descents) for zeta / L(eta) no closer to log(prime powers) than for a comb with the same values at shuffled positions (the true comb not among the 2 closest of 11, 10 seeds) or than uniform random points; DH's kappa changing outside its instrument's bracket, with no eigenvalue crossing zero, or more than once per pair; any kappa change for zeta or L(eta) is an instrument error, not evidence. A-priori remark (proposal): kappa changing only through an eigenvalue crossing zero is automatic for a continuous pencil with positive Gram.
- NODES: (none)

The full proposal, written before any run (`proposal.md` mtime 2026-10-26 08:07 local; the first script run is `get_zeros.sage` at 08:08, the agent's RESULTS.md puts the experiment start at 08:04), is `proposal.md` in this folder (the agent's, copied as it was); the block above is its condensation, also at the top of `compute/sage/kappa_resonance.py`.
Register: `dag/plans/2026-10-26_hints_register.md` C1 (hints H15, H16, with H14); LIVE_PROOF.md section 0.5 (briefs are built from the hints) and section 7.12.6 (Tom's reading: kappa "can change only where the form on the span degenerates").

## How this receipt came to be (read first)
- The run happened on 2026-10-26 (scratch files timestamped 08:04 to 08:45, about 45 min of wall time on a shared machine at load 35-60), executed by an Opus agent in a scratch folder outside this repository (`.../scratchpad/exp_kappa_resonance/`), by hand, script by script, hint-driven from register item C1. It was **packaged here without rerunning anything**: the data files, figures, logs, tables.md, proposal.md and RESULTS.md are the agent's, copied as they were (RESULTS.md verbatim after the verdict block; log.txt is the 32 saved logs concatenated, unchanged, under a header each).
- The scripts are copied **unchanged** into `compute/sage/kappa_resonance/` (byte-identical to the scratch copies, checked with `cmp` at packaging; sha256 below), `dhc/` included: `dhc/common.py`, `funcs.py`, `fl_windows.py`, `jw_copy.py` are byte-identical copies of the files of the same names in `compute/sage/dh_control/` (see `dhc/COPY_NOTE.md`), `dhc/hf_bracket.py` is new in this run. `compute/sage/kappa_resonance.py` is a driver written at packaging time from the logs, the scripts' argument parsing and the agent's RESULTS.md; **it has been syntax-checked only and never executed**. Its verdict rule was evaluated at packaging on the committed `data/analysis_T.json`, `analysis_0.json`, `targeted_crossings.json` (read only, no new measurement) and returns `negative` (resonances) / `consistent` (conservation). The scripts read and write next to themselves, so the driver runs them in a temporary copy.
- **The agent recorded no command lines.** The commands below are reconstructed from each script's argument parsing, the log's own first line, the data file names and the log timestamps; where a parameter is not recoverable it is said so. `gate_ef_T_zeta2.log` (the zeta rows after the corrected zero list) came from a one-off invocation that was not recorded. No log was kept for `fix_zeros.py`, `crossing_stats.py`, `maxima.py`, `plots.py`, `tables.py`, `test_core.py`, `time_one.py` (the last two are timing / unit-test scripts, not part of the run order).
- Departures from the proposal (the agent's RESULTS.md "Objects actually used"): fixed-shape trigonometric tapers in place of mp_window's beta taper (not fixed-shape; about 10 min per L at 60 digits); the 6-function thesis span was not run; L from 0.5 (not 1.0) in steps of 0.005; shuffled / control crossings by interpolation, DH crossings bisected.

## Run
- commands (reconstructed; cwd = the scratch folder, `hf_bracket.py` from its `dhc/` subfolder; order below is logical, the logs carry the real timestamps):
  1. `sage get_zeros.sage` -> data/zeros_gate.json (zeta 2000 zeros by lcalc, L(eta) 700 zeros by PARI `lfunzeros`); `sage -python fix_zeros.py` (the first 400 zeta zeros replaced by mpmath `zetazero`; lcalc's low zeros are off by 5e-10)
  2. `sage -python gate_ef.py T` and `sage -python gate_ef.py 0` (explicit-formula gate at L = 2.5, 4, 6)
  3. `sage -python prec_test.py <span> <dps> <nodes>` for T 60 320, T 100 320, T 100 240, T 140 320, 0 60 320, 0 100 320
  4. `sage -python sweep.py T 80 0.5 7.0 0.005 1 7 data/sweep_T.jsonl` (1120 s, 7 processes) and `... 0 80 ... data/sweep_0.jsonl` (1054 s)
  5. `sage -python analyse.py T`, `... 0`; `sage -python crossing_stats.py`; `sage -python kinks.py T|0`; `kinks_shuf.py T|0`; `kinks_dh.py`
  6. `sage -python sweep.py T 120 0.5 7.0 0.005 20 6 data/check120_T.jsonl zeta,eta,DH` (119 s) and `... 0 ... check120_0.jsonl` (138 s); `sage -python dpscheck.py`
  7. `sage -python targeted.py <omega_c> <taper> 2 7 0.005 data/targeted_<85|114>_<cos2|none>.jsonl` with omega_c = 85.6993484853776 and 114.16334273075698 (28-43 s each); `targeted_analyse.py`; `targeted_split.py`
  8. `cd dhc; sage -python hf_bracket.py 85.69935 3.8 4.7 10` and `... 114.16334 4.5 5.4 10` (about 100 s each; the omega_c and scan arguments are read off the logs, the logs do not record them)
  9. `sage -python sharp_ac.py`; `sharp_list.py`; `maxima.py`; `plots.py` (four figures); `tables.py` (> tables.md)
- spans: S_T = {cos(2 pi k u / L) cos^2(pi u / L)}, S_0 = {cos(2 pi k u / L)}, k = 0..15, support |u| < L/2, exactly fixed-shape; L in [0.5, 7.0] step 0.005 (1301 points); 27 forms per L (zeta Q, W = Q + Pole, Q on M0-perp, eta, DH, arch alone x2, shuffled combs x20); targeted DH spans {cos((omega_c + 2 pi j / L) u) taper, j = -3..3} for L in [2, 7] (1001 points), taper cos^2 or none.
- parameters: dps 80 (mpmath, with gmpy) for the sweeps, dps 120 at every 20th L (66 points) for the check, arch integral Gauss-Legendre 240 nodes (320 compared), shuffled combs random.Random(1001..1010) inside dyadic blocks [2^j, 2^(j+1)), NMAX = 1096; targeted spans and hf_bracket float64; kappa tolerance 1e-70 in analyse.py.
- zeros: zeta: 2000 zeros, first 400 mpmath zetazero, rest lcalc (to 2515); L(eta) = zeta_{Q(cbrt 2)}/zeta: 700 PARI lfunzeros (to 400); DH: dh_control/zeros_DH.json.
- versions: **the logs show none.** At packaging the machine has SageMath 10.9 (2026-05-04), Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1, matplotlib 3.10.8 (queried at packaging; that these are the versions the run used is an assumption, not a record; the agent's RESULTS.md names Sage 10.9, mpmath with gmpy, numpy/scipy/matplotlib, PARI and lcalc from Sage).
- machine: Apple M5 Pro, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; the run's machine is the same by the agent's RESULTS.md, shared and loaded at 35-60 by other agents' jobs).
- wall time: about 45 min in total (agent; sweeps 1120 s and 1054 s, checks 119 s and 138 s, targeted 28-43 s per span, hf_bracket about 100 s per pair, gates about 20 s per span).
- repo commit at packaging: 4ca856da6abf3f1ba6cab00e91ff3443372e917e (main, the base of branch exp/kappa-resonance; the commit that adds this folder follows it). The run used no code of this repository except the read-only zero list `compute/receipts/2026-10-25_dh_control/zeros_DH.json` (hard-coded absolute path in `gate_ef.py`) and the copies of dh_control's instrument in `dhc/`.
- log: log.txt

## Files
**Two files are over 2 MB and are not in git:** the full-spectrum sweeps (27 forms x 1301 L, one JSON line per L, plus the zeta mirror data and 30-digit lambda_1, lambda_2 strings). They live in the agent's scratch folder only; regenerate with step 4 above. The small checks derived from them (`analysis_<span>.json`, `kinks*.json`, `sharp_ac.json`, `crossing_stats.json`, `check120_<span>.jsonl`) are committed.

- `data/sweep_T.jsonl` (12,332,326 bytes) sha256 `1f7c98edd0d53d4e641b5b59f40b6e40adf9e794423ee111bd462c30d29003fe`
- `data/sweep_0.jsonl` (12,328,930 bytes) sha256 `2b0644c10a23eb2a2bdeca75f771e7f4f6b7b0f3d179d7149f76683d9c706728`

- RESULTS.md (verdict, then the agent's RESULTS.md and tables.md verbatim), proposal.md, tables.md, log.txt.
- figures: fig_tracks.png (log|lambda_i(L)| for zeta, eta, DH on both spans, prime-power positions marked), fig_kappa.png (kappa(L): true comb, arch alone, 10 shuffled combs), fig_dh_targeted.png (DH lowest eigenvalue against L on the targeted spans, dh_control bracket and beta threshold), fig_mirror.png (zeta mirror mode and pole).
- data/: analysis_T.json, analysis_0.json (kappa tracks, crossings, features, statistics, mirror), crossing_stats.json, kinks_T/0.json, kinks_shuf_T/0.json, kinks_dh.json, sharp_ac.json, check120_T/0.jsonl (dps 120 at 66 L), targeted_{85,114}_{cos2,none}.jsonl (DH on targeted spans), targeted_crossings.json, targeted_split.json (line / off-line split at each crossing), zeros_gate.json (zeros used by the gate).
- code: compute/sage/kappa_resonance.py (driver) and compute/sage/kappa_resonance/* (including dhc/).

sha256 (`shasum -a 256`, taken at packaging):

```
71dd39735b4ffc18c05e5a19dc9c8dc52412fb232907035e56f56939dea4922e  data/analysis_0.json
a6c0799074dcefc3438d45dc5043ceef8978af28872cb5ad04e329645ed5b432  data/analysis_T.json
b0d4fec26839d1001f99f663a8fa354d48aac25cf96a8857155b1991434c9f7f  data/check120_0.jsonl
19c3d8a696a86564ace90835452eb6e9effb3251ac67d964c6f3181f6157ff48  data/check120_T.jsonl
1e61064c95e5956adbe222025cefb0384c7a7b7c9abca6111e907e53759d1e9b  data/crossing_stats.json
057b9693e0ee8096ea5dc8f130ec8a3a2f5840d012a371ef9ebf1c6c3be47012  data/kinks_0.json
bbc9ea93bdf08fecf15a2f5d647261670debcb0e600e3f7539950c55e85b922b  data/kinks_T.json
ef0ae08b2e1eb6873def5af41ed0a70453d54815fcdf92f2de87b5768c777d22  data/kinks_dh.json
399144b99073e6a6481e43bca56d7b9a2726eb0343f745f5f1e1443bd3a1302b  data/kinks_shuf_0.json
9dc1a5993f701f9d11b61a99360f9a2efec7e95562ffb49a1031669a7fee3bb7  data/kinks_shuf_T.json
8e5790c360cb01eb485c41dcdf4ca3c408ccff20b1e395f953f9444f8611daec  data/sharp_ac.json
a986042fe64918b1e9fd268da08b655cde1ea978070c14b0ccf0aa4c94589972  data/targeted_114_cos2.jsonl
65a9c0dfe80855759b72e1dee3bc50a47bd92f6bb4ddc21d8efc1e55a078e344  data/targeted_114_none.jsonl
1b79008e9fb2623d79ef5a5870b671f6600b4ac3bd7cb3a089f089e0894801e4  data/targeted_85_cos2.jsonl
7b87a6b924fdd27de7be1843aab0cb889ab6445dd87d7a2df7423788260515a2  data/targeted_85_none.jsonl
5c0823fc691aefec2fb8051947870e0c5941dd0b171d070cd5a887fa088d409b  data/targeted_crossings.json
e3a4f0d6e64301062daf07fe0d57ae8235d96f436dab0c34133cd1688d7c82f9  data/targeted_split.json
178c6f0457ead64966a74e2675105b09cba8b772a5e791d9ecf8854751d2027a  data/zeros_gate.json
e09e535af5a236d2d70a760b89d30841bf24c6208ee9b28ecbc0fdd7aaf6dba5  proposal.md
8957fbc707ec8a65d56556b4689a52e9087469f381f745946014822eef13644f  tables.md
2c79c9bdc1733e043db5168339e9a84e7a7ea9f4a7eecac76c5a9dda307302af  fig_dh_targeted.png
b520795f8f925d1e26a7d0f33ed107559d82335399d7ca3e2b207e338307bc8c  fig_kappa.png
7b580c92d1a86faca22e3713a1021f60cad3dd4dcb195206e55509a349bc9f74  fig_mirror.png
206185e361095a5f946ebb3c08808e041733dd69c04fe57c000ebfddb7659ce8  fig_tracks.png
```

The agent's scripts, compute/sage/kappa_resonance/ (byte-identical to the scratch copies; dhc/common.py, funcs.py, fl_windows.py, jw_copy.py also byte-identical to compute/sage/dh_control/):
```
ae3e97b83fcc2847f289310700c52ad5cc3555d83405a39594c86d732d316131  analyse.py
59cda2c8135de099034606691c3a402d3901b45e53156069fb72499bdd2ad9c7  core.py
ceafd2ab48f00493881725086a2dcc9af81039e69fca1db80da2e8c9b5d282df  crossing_stats.py
183e9afa173c8bb0b1b542018c3545e68de3f19a7a21eca0f225067327403fbb  dpscheck.py
3d484898b440bdf9c66401201cbeb4a14fd60ae749a15d6b8dab750a9f1f32a3  fix_zeros.py
97f9bf8bcd5022aab239ca00027ddc88cb18d7d5f471fc73a1756bef7373aa13  forms.py
7fb91983bfaa145251b696465768256c81a34e11296c6119c59d8d6e97bc4d7a  gate_ef.py
40ebdeedea06b55f3ce2d3ba0f875ac79da2785e4dbd8fbe61e6374e6cf94e53  get_zeros.sage
6692704cc64fd86c2f3e564b191e7f2ca2b4dcbd6055ae56b5a9edfaba4e89f6  kinks.py
67d918ffcc5d77d6b0f64a58daade4732873a2e6c0253ce49ecb76103c85e2da  kinks_dh.py
a4d43448f6f38d4d8cfe33179ef9cc84897a08d0203a4d5134c031afbeef0da7  kinks_shuf.py
48ec18efa76a05b7faee79f8b00f42bfbcdefbb6cca6a808822b0bd43c40c592  maxima.py
67dd77f49a9d666dd6e8166fcc41db3abff47d254693076cc1bdefee9e3a9e6c  plots.py
d7b4a774baa9f8f9435d15b14ff0426149bbc23468bf889fba2d19b540be663e  prec_test.py
9070f1d33ef1d332832504202162d55324f39da9bfa7442bd3a95b8b03625b56  sharp_ac.py
9db80edfcc7b8ae67d3c8c98c5a348b439bf39739ac7b1ea678276cc679c05ed  sharp_list.py
5e6b523348a5212771b9ff9d2b1f950b9e8a4997c34f5ed912dd2b4e6e0e1789  sweep.py
dcfffd204df31cc73aebf20835e45a7cd9604e9bb80a9354d01efef325386198  tables.py
b9b383468c3d543a623f88e565759277597beebe956dc1fbdc541f31550fbe88  targeted.py
32f4c4e017b6f81e1c09d217a11d2fc2f1c717a773a94b106eadb65076162db2  targeted_analyse.py
d91a4b002c6e537627cdeb7f96e5dc8728687ba5ea6f493a5e272badca75bdae  targeted_split.py
5a82b57ae0e58b4a3856b899d2116473a052694e103a1adeea0f4e9ed2efabdb  test_core.py
f4abe3cc50035f4367d0b93dab62debc9bd925bbd30a99da9f13cb20c128c0f6  time_one.py
7e02ed36772b0526297c38790455a566eac641ee644f8024852b741c995151ac  dhc/COPY_NOTE.md
3deca692515de570b5c4e3b8e8c2a0973da9f589f69de585cbf7341098485ff1  dhc/common.py
bcfa7b4c81c282fbdc9027ebe182aece419160545d394ff2a8045a87459d8f43  dhc/fl_windows.py
7df70281e9117ad1effae4b3117feec3ea9314d191ccbd515d6a0e555509339e  dhc/funcs.py
62262854c2407d440280f5790d94e1c81ffc4d8ce946f044b805202fbcd34146  dhc/hf_bracket.py
9b0e210023e80d938bbac74bc8efcfd4d7fa91c6b5b1775bf1a850258eddccbd  dhc/jw_copy.py
```
