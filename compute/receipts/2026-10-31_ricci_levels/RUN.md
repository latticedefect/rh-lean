# ricci_levels — 2026-10-31

## Proposal
- QUESTION: Tom, 2026-10-31 ('I think it does', 'run it'): does the thesis's normalised Ollivier-Ricci flow on B_2(p) (236h/236i) put the golden pair entirely on the post-surgery core and shed the CM vertices at every golden level (23, 67, 107, 167, 191, 199), as it does at 167? Controls: every other prime 11 <= p <= 311, dim >= 5.
- HYPOTHESIS: P1: golden pair ker(B^2+B-I) has >= 0.99 of its mass on the core, above the median cusp eigenvector, at every golden level with surgery. P2: every CM vertex (monodromy weight 2 or 3) is shed. P3 (control identity): Schur fixed point = 3. P4: record core sizes.
- REFUTES: P1 NEG: golden core mass < 0.9 or <= the median cusp eigenvector at some golden level with surgery. P2 NEG: CM vertices shed at or below their vertex share, or most CM vertices kept in the core.
- NODES: (none)
- registered in proposal.md (commit dc529e24) before any computation

## Run
- command: `sage compute/sage/ricci_levels.sage`
- sage: SageMath version 10.9, Release Date: 2026-05-04
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: 55d27e24fb179c60a402a82121d55f2ef99e48b6
- parameters: `{"dt": "0.0500000000000000", "recompute_every": "50", "max_steps": "2000", "eps": "1.00000000000000e-8", "factor_floor": "1.00000000000000e-6", "dead_rel": "0.000100000000000000", "golden": ["23", "67", "107", "167", "191", "199"], "controls": "primes 11..311, dim>=5, not golden", "schur_z0": "5.00000000000000", "schur_iters": "60", "ncpus": "14", "timeout_s": "900", "levels": ["23", "67", "107", "167", "191", "199", "47", "53", "59", "61", "71", "73", "79", "83", "89", "97", "101", "103", "109", "113", "127", "131", "137", "139", "149", "151", "157", "163", "173", "179", "181", "193", "197", "211", "223", "227", "229", "233", "239", "241", "251", "257", "263", "269", "271", "277", "281", "283", "293", "307", "311"]}`
- dropped levels (timeout): []
- wall time: 46.0 s
- log: log.txt; per-level data: data/levels.json
