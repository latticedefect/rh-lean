# e8_anisotropy — 2026-12-14

Tom, 2026-12-14: "Put it all in" (E8's first break of round symmetry is Ramanujan's tau; Lean in `Vendor/Whole/Dec14/E8Anisotropy/E8Anisotropy.lean`).

## Proposal
- QUESTION: Is E8's first departure from round symmetry Ramanujan's tau? For the E8 shell S_n (vectors of norm 2n), the degree-8 defect D(n) = sum_{x in S_n} x_1^8 - |S_n| n^4/8 (the round sphere's value is |S_n| (2n)^4 / 128); and, one rung down, the degree-4 defect sum x_1^4 - |S_n| n^2/24 of the two rank-16 lattices E8+E8 and D16+.
- HYPOTHESIS: (a) D(n) = -(3/2) tau(n) for n = 1..10, tau from Sage's delta_qexp (the degree-8 harmonic theta series of E8 has weight 4 + 8 = 12 and is a cusp form, so a multiple of Delta: Venkov); (b) the exact numbers the Lean module checks: |S_n| = 240, 2160, 6720 and sum y_1^8 over the doubled vectors y = 2x = 7296, 1115136, 17321472 for n = 1, 2, 3 (so D = -3/2, 36, -378); (c) the rank-16 degree-4 defects are 16 tau(n) (E8+E8) and 40 tau(n) (D16+) for n = 1..7.
- REFUTES: any n with D(n) != -(3/2) tau(n); any Lean number above off; a rank-16 ratio D/tau that changes with n.
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/e8_anisotropy/e8_anisotropy.py`
- sage: SageMath version 10.9
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: 4a01b7004b141838ee9c7ff07b96ce2293f7d86e (the proposal and script were written before the run and are uncommitted at it)
- parameters: `{"e8_enumerated_shells": [1, 2, 3, 4], "e8_counted_shells": "1..10", "rank16_shells": "1..7"}`
- wall time: 0.1 s
- log: log.txt
