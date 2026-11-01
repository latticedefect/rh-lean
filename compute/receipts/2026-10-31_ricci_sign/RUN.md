# ricci_sign — 2026-10-31

## Proposal
- QUESTION: H93 (Tom, 2026-10-31: '167 is where I think light moves like alpha', 'the ones that don't ... there is your mass gap trapped'): under the thesis's Ollivier-Ricci flow and surgery, is the golden pair entirely on the post-surgery core exactly at the epsilon = -1 golden levels, out of sample (21 strict golden primes <= 3600)?
- HYPOTHESIS: epsilon = -1 => golden core mass >= 0.99; epsilon = +1 => < 0.99 (trapped mass = the gap).
- REFUTES: Fisher p >= 0.2 on the sign x (on core / trapped) table, or mismatches >= matches.
- NODES: (none)
- registered in proposal.md and H93 (commit c57e2d35) before any computation

## Run
- command: `sage -python compute/sage/ricci_sign.py`
- sage: SageMath version 10.9, Release Date: 2026-05-04
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: a937c2a631bf2e8fb11406f5fcb16aaf5592ba26
- parameters: `{"dt": 0.05, "recompute_every": 50, "max_steps": 2000, "eps": 1e-08, "factor_floor": 1e-06, "dead_rel": 0.0001, "on_core": 0.99, "lp": "scipy HiGHS on supp(mu_i) x supp(mu_j)", "procs": 14, "signs": "intake/raw/thesis_rh/sage/_out/154_golden_sign_sequence.json", "source": [23, 67, 107, 167, 191, 199, 251], "test": [383, 461, 499, 677, 1061, 1319, 1459, 1657, 1811, 1831, 2039, 2293, 2617, 2633, 2777, 2861, 3049, 3089, 3229, 3463, 3583]}`
- wall time: 35.6 s
- log: log.txt; per-level data: data/level_<p>.json
