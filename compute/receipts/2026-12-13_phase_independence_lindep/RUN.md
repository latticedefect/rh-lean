# phase_independence_lindep — 2026-12-13

## Proposal
- QUESTION: For the five Hecke eigenvalues of the golden-twist matter over Q(sqrt5) (a = 20, 90, -90, 252, -220 at norms N = 4, 9, 5, 11, 19, parallel weight 6; intake/raw/plans_2026-12-12/glued_genus/NOTES.md) with holonomy angles theta_j = arccos(a/(2 N^(5/2))): does PARI lindep find any small integer relation n_0 pi + sum n_j theta_j = 0 (at 300 and 600 digits), and exactly: is any e^(i theta_j) a root of unity, and do the e^(2 i theta_j) = beta_j/conj(beta_j) (beta_j = a/2 + sqrt(a^2/4 - N^5), beta_j conj(beta_j) = N^5) have nonzero valuation at a prime above p_j = 2, 3, 5, 11, 19, so that the angles with pi are Q-linearly independent (the hypothesis of RH.PhaseIndependence.holonomy_of_logIndependence, intake/raw/plans_2026-12-13/phase_independence)?
- HYPOTHESIS: (a) lindep returns only spurious vectors: max|n| grows with the precision (about digits/6 decimal digits) and the relation does not vanish at twice the precision; (b) no beta_j/conj(beta_j) is a root of unity; (c) each has valuation != 0 at the primes above p_j, and the p_j are distinct, so no multiplicative relation prod e^(i theta_j)^(n_j) = +-1 with n != 0 exists and pi, theta_1..theta_5 are Q-linearly independent; (d) the angles are 71.79, 79.33, 143.61, 71.70, 94.01 degrees.
- REFUTES: a relation with the same vector at both precisions whose value at twice the precision is below 10^-550; a beta_j/conj(beta_j) of finite multiplicative order; a zero valuation at every prime above some p_j.
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/phase_independence_lindep/phase_independence_lindep.py`
- sage: SageMath version 10.9, Release Date: 2026-05-04
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: 37beee85a45388fe295363b71dc7c9c832adca9c (the proposal and script were written before the run and are uncommitted at it)
- parameters: `{"eigenvalues": [[20, 4], [90, 9], [-90, 5], [252, 11], [-220, 19]], "weight": 6, "lindep_digits": [300, 600], "residual_check": "twice the bits"}`
- wall time: 0.1 s
- log: log.txt
