# ricci_flip — 2026-10-31

## Proposal
- QUESTION: H94 (Tom, 2026-10-31: 'the involution is the mechnism of energy trasnfer', '111 crystal and e8'): under the thesis's Ricci flow, in j-coordinates, are the shed vertices exactly fixed points of the Frobenius flip j -> j^p (j in F_p: j = 0 the (111) hexagonal lattice, j = 1728 the (100) square lattice)?
- HYPOTHESIS: Q1: shed is contained in the flip's fixed locus at every level with surgery. C0 (theorem): dead/shed flip-invariant.
- REFUTES: Q1 NEG: fixed share among shed vertices not above the fixed share among all vertices (pooled).
- NODES: (none)
- registered in proposal.md and H94 (commit 69d0f8f6) before any computation

## Run
- command: `sage -python compute/sage/ricci_flip.py`
- sage: SageMath version 10.9, Release Date: 2026-05-04
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: ca8f3c1972ef8d6d0b4a94e95b4309fc54bc040c
- flow parameters: ricci_sign.params `{"dt": 0.05, "recompute_every": 50, "max_steps": 2000, "eps": 1e-08, "factor_floor": 1e-06, "dead_rel": 0.0001, "on_core": 0.99, "lp": "scipy HiGHS on supp(mu_i) x supp(mu_j)", "procs": 14, "signs": "intake/raw/thesis_rh/sage/_out/154_golden_sign_sequence.json", "source": [23, 67, 107, 167, 191, 199, 251]}`
- wall time: 28.8 s
- log: log.txt; per-level data: data/level_<p>.json
