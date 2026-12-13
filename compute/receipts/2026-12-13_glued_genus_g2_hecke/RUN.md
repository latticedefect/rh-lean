# glued_genus_g2_hecke — 2026-12-13

## Proposal
- QUESTION: For the octonion genus (G2 over Z, Coxeter's integral octonions; intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean): what is the degree |K lam(p) K / K| of the Hecke operator of each dominant coroot of G2 (Macdonald: q^<2rho,lam> P_W(1/q) / P_{W_lam}(1/q)); what is q^<lam,rho> times the character of the 7-dimensional representation (weights: the W-orbit of the small coroot and 0) at the trivial Satake parameter, against that degree; and does Gross's mass |zeta(-1) zeta(-5)| / 4 equal 1/|G2(F_2)|?
- HYPOTHESIS: (a) the small coroot (<2rho,lam> = 6, orbit 6) has degree q + q^2 + ... + q^6, the other (<2rho,lam> = 10) q^5 + ... + q^10; (b) q^3 chi_7(trivial) = 1 + q + ... + q^6 = degree + 1 (the zero weight), so the Galois trace of eps^0 + ... + eps^6 is the Hecke eigenvalue plus one; (c) the mass is 1/12096 and |G2(F_2)| = 2^6 (2^6 - 1)(2^2 - 1) = 12096; (d) OctGenus.lean's g2Degree p = sum_{j<6} p^(j+1) agrees with (a) at p = 2, 3, 5, 7, 11, 13.
- REFUTES: any other degree, a Satake difference other than 1, or a mass other than 1/12096.
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/glued_genus_g2_hecke/glued_genus_g2_hecke.py`
- sage: 10.9
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: a6981ef3382f7c8e6fbb7f7973b46e2311d2cdf5 (the proposal and script were written before the run and are uncommitted at it)
- parameters: `{"root_system": "G2", "primes": [2, 3, 5, 7, 11, 13]}`
- wall time: 0.6 s
- log: log.txt
