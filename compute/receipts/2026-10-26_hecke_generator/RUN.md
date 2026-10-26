# hecke_generator -- 2026-10-26

## Proposal
- QUESTION: Is the Krein-Langer generator that realises the window kernel K_eta (L(eta), Gaussian-smoothed, eps = 0.2) as a matrix coefficient <e_eta, exp(itA) e_eta> on the Brandt module an element of the Hecke algebra (L7 'look for a v', stopped 2026-10-24 before any fit; L8; LIVE_PROOF 7.12.6 / 7.12.15) at p = 167, 1013, 5003: commutators with T(2,3,5,7), distance to the commutant, projection onto span{T(n)}, gauge-free membership on the cyclic space, window-span membership against fake eigenvalues, and the pencil Pi_1 version with the photon as ghost?
- HYPOTHESIS: The generator demanded by the window kernel lies in the Hecke algebra on the orbit span: gauge-minimised commutator and projection residual at the optimiser floor and decreasing with N (167 -> 1013 -> 5003); d_Gross at the d_free level and clearly below the random-mass control; d_win (A in span{T(n): n < N}) small and clearly below the fake-eigenvalue (Sato-Tate) control.
- REFUTES: Gauge-minimised residuals at the random-control level (about 1 for the projection), not improving with N; d_win at the fake-eigenvalue level. Restatement (no content either way): d_Gross equally small for random masses (a large maximal abelian algebra realises any window measure). Pi_1: a Hecke element's only ghost is the photon, of fixed small pencil mass; a kernel ghost far heavier (the pole) is not Hecke.
- NODES: (none)

The full proposal, written before any run (2026-10-26 06:57 EDT), is `proposal.md` in this folder; the block above is its condensation, also at the top of `compute/sage/hecke_generator.py`.
Register: LIVE_PROOF.md section 7.10 tracks L7 ("look for a v", stopped 2026-10-24 before any fit was run) and L8 (`KreinLanger.lean`), section 7.12.6 and 7.12.15; section 0.4 item 4 (part D of this run answers it).

## How this receipt came to be (read first)
- The run happened on 2026-10-26 (scratch files timestamped 06:57 to 07:31, about 30 min of compute plus writing), executed by an Opus agent in a scratch folder
  outside this repository (`.../scratchpad/exp_hecke_generator/`), by hand, script by script. It was **packaged here without rerunning anything**: the data files,
  logs, tables.md and RESULTS.md are the agent's, copied as they were (RESULTS.md verbatim; log.txt is the saved logs concatenated with headers; the headers carry the agent's own
  command lines from its RESULTS.md section 10).
- The scripts are copied **unchanged** into `compute/sage/hecke_generator/` (byte-identical to the scratch copies, sha256 below). `compute/sage/hecke_generator.py` is a driver
  written at packaging time from the agent's command list; **it has been syntax-checked only and never executed**. Its verdict rule was evaluated at packaging on the committed
  winfit_5003.json / hg_5003.json (read only, no new measurement) and returns `negative`. The scripts read and write next to themselves, so the driver runs them in a temporary copy.
- The first build attempt at p = 5003 was stopped (`hecke_matrix(5003)` did not finish); its arguments were not recorded. `hg_1013_run1.*` is the first 1013 run, before the Part C inertia guard
  was added; `hg_1013.*` is the one used. `winfit_5003_nst40.*` is the 40-start run; `winfit_5003.*` the 150-start run used.
- `hg_common.py` imports `mp_window` read-only from `/Users/tomblackburn/Developer/rh-lean/intake/raw/research/sage_2026-10-24/pontryagin_index/` (in this repository, absolute path hard-coded).

## Run
- commands (the agent's, RESULTS.md section 10; cwd = the scratch folder):
  1. `sage build_level.sage 167 8 47` (18 s) -> level_167.npz/.json
  2. `sage build_level.sage 1013 4 47` (1 min 34 s) -> level_1013.npz/.json
  3. `sage build_level.sage 5003 8 43` (4 min 51 s; the first attempt was stopped in `hecke_matrix(5003)`) -> level_5003.npz/.json
  4. `sage zeros.sage` (0.1 s) -> zeros.json
  5. `sage -python hg_run.py 167 1500` (17 s), `... 1013 1500` (3 min 33 s), `... 5003 1500` (12 min 2 s) -> hg_<p>.json
  6. `sage -python winfit.py 167 40` (7 s), `... 1013 40` (3 s), `... 5003 150` (2 min 18 s; also `... 5003 40`) -> winfit_<p>.json
  7. `python3 hg_tables.py 167 1013 5003 > tables.md`
- levels: p = 167 (H = 15, N = 1, orbit span n <= 40 = Z, L = log 41 used), 1013 (H = 85, N = 9, short window L = 2.197), 5003 (H = 418, N = 46, honest window L = 3.829).
  **p = 20021 was not run**: its cached receipt fails the W T_q = T_q W check (the left-order pairing is not W there), and T_q for every prime q < 185 at H = 1669 is outside the budget.
- parameters: epsilon = 0.2 at all levels; 41 grid points on [-L/2, L/2]; GAUGE_ITERS = 1500; numpy rng seed 20261026; Brandt matrices B_q for primes q <= 47 (167, 1013) and q <= 43 (5003) from Sage `BrandtModule(p).hecke_matrix(q)`;
  D = -108 CM cells (167: 7, 8, 14; 1013: 50, 55, 56; 5003: 199, 402, 404); winfit starts 40 / 40 / 150.
- precision: Brandt data exact integers; zeros PARI `lfunzeros` 38 digits (69 zeros of L(eta), 13 of zeta, 22 of L(chi_-3) to height 60); fits, commutators, projections float64 (numpy/scipy); moments and Toeplitz minors mpmath 60 digits.
- versions: **the logs show none** (the only version-like line is a `time` output). The agent's RESULTS.md names Sage 10.9. At packaging the machine has SageMath 10.9 (2026-05-04), its Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1, PARI 2.17.1;
  that these are the versions the run used is an assumption, not a record.
- machine: Apple M5 Pro, macOS 26.5.1 (Darwin 25.5.0, arm64) (queried at packaging; the run's own machine is the same by the agent's RESULTS.md section 10).
- wall time: about 30 min of compute in total (agent, budget 2 h). Per job as listed above.
- repo commit at packaging: 85d3e29b0f44de2fd88e8fecd4e72efd9e237217 (main, the base of branch exp/hecke-generator; the commit that adds this folder follows it). The run itself used no code of this repository except the read-only import above.
- log: log.txt

## Files
All files are under 2 MB except one; **the three `level_<p>.npz` caches are not in git** (`.gitignore` line 18 ignores `compute/receipts/**/*.npz`; they are regenerable caches of Brandt data, not outputs, and they were not force-added). They live in the agent's scratch folder only; regenerate with `sage build_level.sage <p> <ncpu> <qmax>` (commands above; their small checks `level_<p>.json` are committed):

- `level_167.npz` (34,444 bytes) sha256 `b7210d8f99ebe827e0433c0aba3ac1eed77c207878553fa69777dfd642efe619`
- `level_1013.npz` (931,564 bytes) sha256 `9ee8497253850371caf9d8dc9f77a9d459641c3514feb17235819d7cd65e090d`
- `level_5003.npz` (20,978,726 bytes, over 2 MB) sha256 `708203f115c9c1522ca942cd2614427e5fe59a651004ccde44ac11141598487a`

- RESULTS.md (verdict, then the agent's RESULTS.md verbatim), proposal.md, tables.md (the agent's tables), log.txt.
- data: hg_167.json, hg_1013.json, hg_1013_run1.json, hg_5003.json (parts A-F); winfit_167.json, winfit_1013.json, winfit_5003.json, winfit_5003_nst40.json; level_<p>.json (build checks; the .npz caches are not in git, see above); zeros.json.
- code: compute/sage/hecke_generator.py (driver) and compute/sage/hecke_generator/*.

sha256 (`shasum -a 256`, taken at packaging):

```
97d1463a3574d6250a998f5bc4d829539f8c43ee9471c0a9e4da39f350a88dec  hg_1013.json
38330661d64f29182217f340c96877ddae808b76029e1edc8cf0122bce52f9b0  hg_1013_run1.json
994963df4ed3d9d0c6ecebda06969ab1c5b8a94382b8a1632a6ca5c3638a2e20  hg_167.json
ef06f0ee57a1c40fbd095b8d3394f6243a6937cdb9c226435660c573d2c439c1  hg_5003.json
7870b4ca181584d8048f02981698ecd2280ff99084d68c19215b560c04cc3947  winfit_1013.json
73aac6093a972f165ce6d947c83a407d167d930de18b3b21ccb2fe01bbe8fc89  winfit_167.json
efb2c6a4eb7280c0c40272784d4cabad9fae3e43325f506d11f39363d0ddda38  winfit_5003.json
a81f1bf447c4e3c8efa866173d0d64663ec7ceb747ad5267eba6aaebfc37c2d3  winfit_5003_nst40.json
43bce83aa9eed21f26a3e54e91e1aa20f85424f572cafcdd4e6da6479077c417  level_1013.json
cca106569e36580e664dfa81b462089e096ec4507b7c9ed9d28ddc9e1c156910  level_167.json
a808d5d98d6ee79bce2925c81b478b540964f05133d3a2b4737241837c1c587b  level_5003.json
b7210d8f99ebe827e0433c0aba3ac1eed77c207878553fa69777dfd642efe619  level_167.npz
9ee8497253850371caf9d8dc9f77a9d459641c3514feb17235819d7cd65e090d  level_1013.npz
e651bfc47c771dae6ca2bdbd00b64e167fecf987fbe0483d99f7bebf2d124c92  zeros.json
3ff20cd3ad20255e62f8954ae5076e1355854d02789335c1bbcd579cc244c945  proposal.md
762f2e079f57caa098e9642e05836e853ad8151c9e5ec76af29d0dc1588e6041  tables.md
```

The agent's scripts, compute/sage/hecke_generator/ (byte-identical to the scratch copies):
```
8bdb7a1fec1f11057bc1ed03e482f0d01e07bc4934fac5144b83f0c8106c66c0  build_level.sage
e0be479d8c6698b4ce0d1c746714cec795fafd06419bc207a403e730b2e08524  hg_common.py
54e72490527d24f2279c7f00782b54daf83634f5ed9718c51bfdaa346be759f8  hg_run.py
a99f0c39de69a9b5b0ea9c562d017736d61d849e31ee64feb14084de5d86d6d7  hg_tables.py
6d3d9b89587eeb73d9356f3f1debd50fccca3f933162df7d488bdbe3a8433474  winfit.py
27c31a389a9116a75c3b9f44219bf2942a9b9ec63bd753f58db1d3e5f0e88d71  zeros.sage
```
