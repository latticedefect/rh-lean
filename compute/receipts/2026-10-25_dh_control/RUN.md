# dh_control -- 2026-10-25

## Proposal
- QUESTION: Does the window form's negative-square count kappa(Arch - Comb on a span) (and the box-versus-line zero count) detect off-line zeros when they exist, using Davenport-Heilbronn (no Euler product, functional equation, off-line zeros from height 85.7) and the Epstein combinations F_c = (Z_1 + c Z_2)/2 of Q(sqrt-5) as controls, against zeta, L(eta), zeta_K, L(chi_-4)L(chi_5), L(chi_-4) baselines?
- HYPOTHESIS: Off-line quartets contribute 4 Re[ghat(gamma + i delta)^2], which can be negative, so kappa(Q) >= 2 (pole-bearing; W = Q + Pole has a negative square) or kappa(Q) >= 1 (pole-free) when the span resolves an off-line quartet; baselines keep kappa = 1 (zeta, zeta_K), 0 (L(eta), L(chi_-4)L(chi_5), L(chi_-4)); the standard spans (highest frequency 24.6, 18.1, 15.4 at N = 46, 185, 463) cannot reach DH's first off-line pair (height 85.7), so kappa(Q_DH) = 0 there is no information; a span centred on 85.7 sees it; the box count gives N_box - N_line = 2 per off-line pair.
- REFUTES: Window form blind: a control has an off-line quartet with gamma inside the span's reach and |beta - 1/2| >= 0.3, the explicit-formula gate E passes, and kappa(Q_control) (resp. n-(W)) still equals the baseline value on every such span and N. Box count blind: a strip contains a confirmed off-line zero and N_box = N_line. A failed gate E or a baseline kappa differing from the existing receipts invalidates the run (convention error), not the instrument.
- NODES: (none)
- NODES NOTE: none; this is an instrument control (it bears on how far the Pontryagin-index window form and the box-versus-line count can be trusted, not on any node of dag/nodes.yaml).
- REGISTER: LIVE_PROOF.md section 8: the Davenport-Heilbronn controls proposed 2026-10-20 16:34 and 2026-10-22 22:30 and never run (section 8 preamble 'Never run'; section 7.12 l.2070)
- The proposal as written before the run is proposal.md (this folder); the block above is its condensation, also at the top of compute/sage/dh_control.py.

## Provenance (read this first)
- The run happened on 2026-10-25 (scratch files timestamped 21:40 to 22:41), by a Sonnet agent, in a scratch directory outside this repository
  (`.../scratchpad/exp_dh_control/`), driven by hand, script by script. It was **packaged afterwards, on branch `exp/dh-control`, without rerunning**:
  no number in this folder was computed at packaging time. Every .json, .md table and log here is a copy of the scratch file of the same name.
- The scripts are copied verbatim into `compute/sage/dh_control/` (not edited; two scratch-only files, `t1.py` and `dbg.py`, are included for completeness).
  `compute/sage/dh_control.py` is a driver written at packaging time that calls them in the run's order. **It has not been executed as a whole.**
  Its stage list and arguments are reconstructed from each script's `Usage:` line, the log headers and the numbers in RESULTS.md; the exact command
  lines of the original run were not recorded (only `run_mpA.sh` / `run_mpA2.sh`, which give the mp_cos_A.py calls). Where an argument is not
  determined by a log (process counts, the order of runs) the driver's value is a reconstruction.
- Packaging-time checks on the driver: it parses, `--dry-run` lists the 58 stages (one is a file copy), and `--verdict-only <scratch folder>` returns the verdict below from the
  copied json outputs (no new measurement; it only reads them).
- Not preserved from the original run: the exact command lines; stdout of `attribution.py` (its numbers appear only in RESULTS.md: B c = 1/2 cosine span N = 46
  and DH targeted span N = 185), of `l2_check.py` and `fe_quick.py` (numbers quoted in RESULTS.md); `zeros_L2.log` is empty (the L(chi_-4)L(chi_5) zero
  table was killed to save time, no `zeros_L2.json`); `zeros_ZK.json` exists (height 60) but no table or gate E uses it. `zeros_DH.json` is the height-130 run,
  `zeros_DH_H100.json` the earlier height-100 run (it carries the low-box / real-axis scan: none).

## Run
- command (original, by hand, from the scratch directory): `sage -python <script>.py <args>` per script; e.g. `sage -python mp_cos_A.py 46 12`, `MPLEVELS=coarse sage -python mp_cos_A.py 185 14` (run_mpA.sh, run_mpA2.sh).
  Command of the driver (for a rerun, a new dated folder): `sage -python compute/sage/dh_control.py` from the repository root.
- language/tools: Python (not .sage) with mpmath under Sage's interpreter (`sage -python`). Sage 10.9, mpmath 1.4.1, numpy, scipy per proposal.md; no log prints a version.
  At packaging time `sage --version` prints `SageMath version 10.9, Release Date: 2026-05-04`.
- machine: macOS (Darwin 25.5.0) per the packaging session; the run's own machine-load note: load average 22 to 30 throughout, other jobs present, so all
  wall times are inflated by contention.
- repo commit at packaging time (HEAD of branch `exp/dh-control` before the packaging commit; identical to main): `02e189d893a59339813b277a23b1ee8e53cea9d8`. The run itself did not touch the repository.
- parameters: `{"NS": [46, 185, 463], "OC_DH": "85.69934849", "OC_DH2": "114.16334273", "ZERO_RUNS": [["DH", 100, 2], ["DH", 130, 3], ["B3", 100, 3], ["B0.5", 100, 3], ["ZK", 60, 3]], "LOWBOX": [["DH", 100, 2], ["B3", 100, 3], ["B0.5", 100, 3]], "MP_NPROC": {"46": 12, "185": 14, "463": 14}, "MP_LEVELS": {"46": "coarse,fine", "185": "coarse", "463": "coarse"}, "PHOTON": [["DH", 0.3, 20], ["DH", 20, 40], ["DH", 40, 60], ["DH", 60, 80], ["DH", 80, 100], ["DH", 100, 120], ["ZK", 0.5, 20], ["L2", 0.5, 20], ["ZK", 20, 40], ["L2", 20, 40], ["ZK", 40, 60], ["L2", 40, 60], ["B0.5", 0.5, 10], ["B0.5", 10, 20]], "GATE_E": [["zeta", 46, 12.0], ["zeta", 46, 25.0], ["DH", 46, 60.0], ["DH", 46, 82.0], ["DH", 46, 85.7], ["DH", 185, 85.7], ["DH", 185, 114.2], ["B0.5", 46, 15.4], ["B0.5", 46, 30.0], ["B0.5", 185, 15.4], ["B3", 46, 3.66], ["B3", 46, 14.0], ["B3", 185, 21.0]], "ATTRIBUTION": [["DH_HF", 185, "85.69934849"], ["B0.5", 46, "cosine"]], "dps_zeros": 25, "dps_cosine_span": 60, "float64_spans": "thesis,cosine,hf"}`
  Precision: zeros and box counts mpmath 25 digits; cosine-span forms 60 digits (two tanh-sinh levels at N = 46, ONE coarse level at N = 185, 463, noise threshold 1e-31);
  thesis, HF and gate-E forms float64. Window: L = log N, delta = min(L/4, 1/4); no random seeds are used.
- wall time (from RESULTS.md and the logs): total about 75 minutes (budget 60). zeros: DH to 100: 61 s (2 procs), to 130: 111 s, B c = 1/2: 449 s, B c = 3: 862 s.
  Gate E: seconds each. float64 forms (8 functions x 2 spans): about 40 s (N = 46), 70 s (185), 100 s (463). HF scans: about 1 min per N.
  60-digit A-matrices: N = 46 1356 s with two levels (12 procs, 8433 CPU-s), N = 185 coarse 352 s, N = 463 coarse 432 s (14 procs). A two-level N = 185 run was killed after about 16 min.
- log: log.txt

## Files
- RESULTS.md (verdict, then the agent's RESULTS.md verbatim), proposal.md, tables.md, zero_tables.md, hf_table.md (the agent's tables, also inside RESULTS.md)
- data: fl_N46_thesis_cosine.json, fl_N185_thesis_cosine.json, fl_N463_thesis_cosine.json, fl_N46_hf_hf.json, fl_N185_hf_hf.json (float64 forms);
  hf_scan_N46/185/463.json (targeted-span scan); mp_Q_46/185/463.json (60-digit cosine span); zeros_DH.json, zeros_DH_H100.json, zeros_B3.json, zeros_B0.5.json, zeros_ZK.json
- code: compute/sage/dh_control.py and compute/sage/dh_control/*.py

## Excluded from git (caches, not outputs; the A-matrices behind mp_Q_*.json, regenerated by mp_cos_A.py)
- mp_A_185.pkl (1538481 bytes) sha256 8ef400b96ff3b3c73a70765f80e4ebcc980516e1743bfadcd1ce818c68c3bfca
- mp_A_46.pkl (818006 bytes) sha256 e26741afa33d9634bb2887b3d49fc610e82bbe43ee42a5a0c0df173d972eab70
- mp_A_463.pkl (3797150 bytes) sha256 790cf18b63516694c00f599502425517af3c5c39051936de74fff9805ba42638

No other file is excluded; every .json is under 2 MB (largest 14.7 KB).
