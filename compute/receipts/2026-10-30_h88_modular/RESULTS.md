# h88_modular (H88′) — RESULTS (partial: the registered pre-check)

VERDICT (partial): P4 NEG and P2 NEG by the registered pre-check A2 — the naive modular structure (state from the Eichler
weights) is not the modular half of the level's window form. T1 and T3 (the registered class for K) not run yet.

## The pre-check, on the bit-11 data (receipt 2026-10-30_icosian_167, branch exp/icosian-167 @ f267a48)
The level-(167) Eichler order over ℚ(√5): `h = 466`, Eichler weights `e_i`: 464 × 1, one 2, one 3 (`Σ 1/e_i = (167² + 1)/60`
exactly). The naive modular flow's frequencies are `log(e_j/e_i) ∈ {±log 2, ±log 3, ±log(3/2)}`, each with non-zero weight
(the two non-trivial classes against the 464 others). Over ℚ(√5) the {2,3,5} part of the prime side has frequencies
`log N𝔭^k`, `N𝔭 ∈ {4, 5, 9}` (2 and 3 inert, 5 ramified): `log 2, log 3, log(3/2)` lie outside the multiplicative group
⟨4, 5, 9⟩, so by A2 P4 is NEG with no fit, and P2 (reproduction beyond x < 7) fails with it.

## Reading
The Eichler-weight state is the wrong state: its modular frequencies are the unit-group ratios 2, 3 (from the classes with
extra units, A₅-subgroups of orders 2, 3), not the norms 4, 9 of the inert primes. The {2,3,5}-smoothness Tom predicted holds
(A1); the arithmetic of ℚ(√5) rules out this state as the window form's modular half. The candidate the amendments name for
"the scaling flow as modular group" is the Bost–Connes system over ℚ(√5) (frequencies `log N𝔞`, partition function
`ζ·L(χ₅)`), not tested here; T3 (K in the algebra of the B(𝔭), W, diag(e_i)) remains to run.
