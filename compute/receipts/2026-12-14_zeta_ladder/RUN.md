# zeta_ladder — 2026-12-14

Tom, 2026-12-14: "Yes, build them" (the regular rungs of zeta(1 - k) and the Eisenstein congruence primes; Lean in `Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean`).

## Proposal
- QUESTION: Do the statements of the Lean module RH.ZetaLadder (Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean) agree with an independent Sage computation, and does the cited Eisenstein congruence hold numerically where the Lean does not prove it? Checked: (a) the Lean tables bTable (B'_0..B'_100) and zetaNumTable (numerators of zeta(1-k), k = 2..100 even) against Sage's bernoulli; (b) the stated values zeta(1-k), k = 2..32, and riemannZeta(-1..-23) against mpmath's zeta at 60 digits; (c) the regular rungs (numerator +-1) to k = 2000 and abs(B_k) > k for even 18 <= k <= 2000, and the inequality 2m 63^(2m) < 2 (2m)! 10^(2m) for 9 <= m <= 1000; (d) dim S_k(SL2(Z)) from Sage's CuspForms against floor(k/12) - [k = 2 mod 12], even k <= 240; (e) the factorisations of the breaks k = 12..32 and primality of every factor (and the factorisations to k = 60); (f) the Eisenstein congruence: for k = 12..22 the normalised cusp form's a_k(p) = 1 + p^(k-1) mod every prime of the numerator, every prime p < 200; for k = 24..32 every prime of the numerator divides charpoly(T_2 | S_k) at 1 + 2^(k-1); (g) the readings: B_8 = B_4, the E_4, E_8, E_12 coefficients, the Leech q^2 coefficient 196560 = 3*65520 = 72*2730, the Siegel mass numerator = 691 N12 N16 N18 N20 N22, den B_k = prod of primes p with p-1 | k (k <= 100), 37 the smallest irregular prime, zeta(1-k) = -1/12 only at k = 2, 14 (k <= 2000).
- HYPOTHESIS: Every Lean table entry and stated value agrees exactly; the regular rungs are exactly 2, 4, 6, 8, 10, 14 to k = 2000 and abs(B_k) > k from 18 to 2000; the dimensions match the formula; every listed factor is prime and the products are the numerators; the Eisenstein congruence holds at every tested (k, p) and every prime of N_k divides charpoly(T_2) at the Eisenstein eigenvalue for k = 24..32; the readings hold.
- REFUTES: any mismatch between a Lean table entry or stated value and Sage; a regular rung outside the six weights; a dimension off the formula; a listed factor not prime; a (k, p, l) with a_k(p) != 1 + p^(k-1) mod l.
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/zeta_ladder/zeta_ladder.py`
- sage: SageMath version 10.9; mpmath 1.4.1
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: 41f20e073e0088893010b37c3acc5b5a7b33f2cb (the proposal, script and Lean module were written before the run and are uncommitted at it; the Lean tables were generated with Sage beforehand in an unfiled quick test, and this run re-derives them independently)
- parameters: `{"K_table": 100, "K_regular": 2000, "m_growth": [9, 1000], "K_dim": 240, "eis_primes_below": 200, "factor_to": 60, "mp_dps": 60}`
- wall time: 0.4 s
- log: log.txt
- The script was run three times; this log is the third run. The later runs follow cosmetic edits only (docstrings of the Lean module, and the labels of this receipt's tables, which had a `|` that broke the markdown). Checks and values are identical in all three.
