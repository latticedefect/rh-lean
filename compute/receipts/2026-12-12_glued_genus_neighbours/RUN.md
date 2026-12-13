# glued_genus_neighbours — 2026-12-12

## Proposal
- QUESTION: For the genus of even unimodular lattices of rank 16 (classes E8+E8 and D16+), how many of the Kneser 2-neighbours of each class lie in each class (the gluing operator T_2 of intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean, RH.GluedGenus.rank16); and do the automorphism group orders and first theta coefficients used there for rank 8 and rank 16 hold?
- HYPOTHESIS: (a) every class has (2^8-1)(2^7+1) = 32895 2-neighbours and E8 has (2^4-1)(2^3+1) = 135, all E8; (b) |Aut E8| = 696729600, |Aut E8+E8| = 2*696729600^2, |Aut D16+| = 2^15*16!; (c) n(i,j)*|Aut j| = n(j,i)*|Aut i| (Kneser/Eichler reciprocity in this direction); (d) the eigenvalues of T_2 are 32895 and 1800 (1800 = tau(2)(2^3+2^2+2+1) + (2^4+...+2^10) + 2^7, the parameter Delta_11[4]+[7]+[1] of Chenevier-Lannes as recalled, not checked against the book); (e) theta coefficients: E8 240, 2160, 6720; rank 16 both 480, 61920, 1050240.
- REFUTES: any of (a)-(e) failing as measured; a neighbour that is not even unimodular; a root count other than 480.
- NODES: (none)

## Run
- command: `sage -python compute/sage/glued_genus_neighbours/glued_genus_neighbours.py`
- sage: SageMath version 10.9, Release Date: 2026-05-04
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: d0e27d87ca8cde43ee20dfa1c5a1f784d37714d9 (the proposal and script were written before the run and are uncommitted at it)
- parameters: `{"p": 2, "ranks": [8, 16], "theta_norms": [2, 4, 6]}`
- wall time: 351.4 s
- log: log.txt
