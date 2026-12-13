# glued_genus_extra_dimension — 2026-12-12

## Proposal
- QUESTION: Does a harmonic polynomial of degree d act on the glued lattices as 2d extra dimensions, so that each rung's harmonic theta series first lands on a cusp form when n + 2d reaches the next level: E8 (n = 8) at d = 8 on Delta, E8+E8 (n = 16) at d = 4 on Delta, Leech (n = 24, no roots) at d = 12 on Delta^2 (intake/raw/plans_2026-12-12/glued_genus, NOTES 'The extra dimension', Tom: 'Make it a receipt')?
- HYPOTHESIS: Exact rational sums of the zonal harmonic of degree d about a shortest vector v over the shells: (a) E8, shells 1..5: d = 2, 4, 6 give 0; d = 8 gives a multiple of tau(1..5) = 1, -24, 252, -1472, 4830; (b) E8+E8, shells 1..3: d = 2 gives 0; d = 4 gives a multiple of tau(1..3) = 1, -24, 252; (c) Leech, shells 2 and 3 (norms 4, 6): d = 2..10 give 0; d = 12 gives a multiple of the Delta^2 coefficients 1, -48; the norm-6 shell has 16773120 vectors; (d) the roots of E8+E8 and of D16+ are exactly 3-designs.
- REFUTES: a nonzero sum below the predicted degree; a degree-8 / degree-4 / degree-12 ratio other than tau or the Delta^2 coefficient; a shell count other than the known one.
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/glued_genus_extra_dimension/glued_genus_extra_dimension.py`
- sage: SageMath version 10.9, Release Date: 2026-05-04
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: 12ce8ddcb7d37347c147a7d3abebe77311601e84 (the proposal and script were written before the run and are uncommitted at it; the quick test it repeats is intake/raw/plans_2026-12-12/glued_genus/scratch/extra_dimension.py)
- parameters: `{"E8_shells": 5, "E8E8_shells": 3, "Leech_shells": [2, 3], "chunk": 2000000}`
- wall time: 2.1 s
- log: log.txt
