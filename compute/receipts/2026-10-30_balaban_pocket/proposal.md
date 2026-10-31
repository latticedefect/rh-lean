# balaban_pocket — proposal (registered 2026-10-30, before any computation)

Tom: "Bałaban-type blocking". Reading: an RG step from level x to x² (support a → 2a); Bałaban's small-field / large-field
split = the window form's bulk (margin) vs its near-null pocket (the ground-state directions that null the zeros). If the
bulk margin is uniform in x and the pocket is low-dimensional and flows under blocking (pocket(x²) ≈ dilated pocket(x) +
new directions), each step reduces to a finite-dimensional large-field problem.

## Method
ζ's window form `W_x` (smooth basis `(1−u²)⁴P^{(8,8)}_{2j}`, harness of `edge_scan.py`, float64, J = 40 + 30a) at
`x ∈ {2.99, 4.48, 7.39, 12.2, 20.1, 33.1, 54.6}`. (1) Spectrum of the pencil `(W, Gram)`: counts `n(ε)` of eigenvalues below
`ε ∈ {1e−6, 1e−4, 1e−2}`, the first eigenvalue above `1e−2` (the bulk margin `m(x)`), and the largest. (2) Blocking map
`D`: dilation `g(w) ↦ 2^{−1/2} g(w/2)` from windows at support a to support 2a (L²-isometric), expressed in the bases
(least squares on a fine grid); pocket subspace `P(x)` = eigenvectors with eigenvalue `< 1e−4`; principal angles between
`D P(x)` and `P(x²)` for the pairs `(2.99, 8.94), (4.48, 20.1), (7.39, 54.6)` (compute `W` at 8.94 too).
Also count `N(T)` (zeros of ζ below the window's resolved height) for comparison with `n(1e−4)`.

## Registered predictions
P1 (small field): the bulk margin `m(x)` stays above `1e−2` and does not decrease below a fixed constant across the
levels (POS: `min m(x) ≥ 1e−2` and no downward trend over the last four levels; NEG: `m(x)` decreasing toward 0).
P2 (large field): `n(1e−4)` grows slowly (≤ 10 at x = 54.6) and tracks the number of resolved zeros.
P3 (flow): `D P(x)` lies within principal angle `< 0.3` rad of a subspace of `P(x²)` (the pocket flows) for all three pairs.
POS overall if P1–P3 POS; NEG if P1 NEG (no uniform small-field margin: the Bałaban split fails at the first step).
Cap 30 min; verdict in RESULTS.md; §8 if NEG.
