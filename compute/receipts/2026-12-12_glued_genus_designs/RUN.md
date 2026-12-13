# glued_genus_designs — 2026-12-12

## Proposal
- QUESTION: What is the spherical-design strength of the E8 roots (240), the 120 unit icosians (600-cell) and the Leech minimal vectors (196560), the objects of the gluing Z2 -> E8 -> Leech (intake/raw/plans_2026-12-12/glued_genus); and does the binary icosahedral group have its first harmonic invariant in degree 12 (Klein), as the 600-cell's strength requires?
- HYPOTHESIS: (a) exact (Delsarte-Goethals-Seidel: X is a t-design iff S_k = sum_{x,y} C_k^{(n/2-1)}(<x,y>/r^2) = 0 for 1 <= k <= t): strengths 7, 11, 11, with S_8 != 0 for E8 and S_12 != 0 for the other two; (b) the random-direction moment test of designs.py (another session's script) gives the same three numbers; (c) the Molien series of the binary icosahedral group on R^4 (left multiplication), times (1 - t^2), has coefficient 0 in degrees 1..11 and >= 1 in degree 12.
- REFUTES: any strength other than 7, 11, 11; a harmonic invariant of the binary icosahedral group below degree 12.
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/glued_genus_designs/glued_genus_designs.py`
- sage: SageMath version 10.9, Release Date: 2026-05-04
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: d0e27d87ca8cde43ee20dfa1c5a1f784d37714d9 (the proposal and script were written before the run and are uncommitted at it)
- parameters: `{"kmax": 14, "random_trials": 4, "seed": 1, "leech_rows_checked": 5, "molien_degree": 30}`
- wall time: 1.1 s
- log: log.txt
