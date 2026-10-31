VERDICT: NEG — Weil's window form for ζ is not in the cone of the arithmetic atoms (pole square, Lévy atoms, prime atoms `1 ∓ cos(τ log n)`, mixed translate atoms). Relative Frobenius residual `0.42` at `x = 20.09` (`J = 85`; `0.62` at `J = 20`), against the registered NEG line `1e−2`; it is `0.25` at `x = 7.39` and already `0.058` (`J = 56`) / `0.10` (`J = 20`) at `x = 2.99`. The Davenport–Heilbronn control does not separate from ζ, so the fit has no arithmetic content.

## Residuals (relative Frobenius `‖W − Σ c_k Q_k‖_F / ‖W‖_F`, NNLS, columns normalised; `λ_min` in the Gram = I basis)
| func | a | x | J | λ_min(W) | FULL | NOPLUS | NOPOLE | A-ONLY | RANDCONJ | active/atoms | pole coeff (FULL) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Z | 0.5476 | 2.99 | 20 | 1.0e-07 | 1.003e-01 | 1.003e-01 | 1.003e-01 | 3.539e-02 | 3.927e-01 | 9/806 | 0 |
| Z | 0.5476 | 2.99 | 56 | -8.9e-12 | 5.834e-02 | 5.834e-02 | 5.834e-02 | 1.827e-02 | 6.364e-01 | 12/806 | 0 |
| Z | 1 | 7.39 | 20 | -1.5e-14 | 4.039e-01 | 4.039e-01 | 4.039e-01 | 1.075e-01 | 5.979e-01 | 7/838 | 0 |
| Z | 1 | 7.39 | 70 | -1.7e-14 | 2.504e-01 | 2.504e-01 | 2.504e-01 | 3.990e-02 | 6.011e-01 | 8/838 | 0 |
| Z | 1.5 | 20.09 | 20 | -1.7e-14 | 6.230e-01 | 6.235e-01 | 6.230e-01 | 1.863e-01 | 7.570e-01 | 7/1058 | 0 |
| Z | 1.5 | 20.09 | 85 | -2.7e-14 | 4.212e-01 | 4.212e-01 | 4.212e-01 | 6.109e-02 | 6.537e-01 | 9/1058 | 0 |
| Z | 2 | 54.60 | 100 | -6.4e-14 | 5.487e-01 | 5.487e-01 | 5.487e-01 | 7.781e-02 | 7.218e-01 | 9/2602 | 0 |
| DH | 1.5 | 20.09 | 85 | 4.3e-17 | 2.302e-01 | 2.582e-01 | 2.302e-01 | 1.159e-02 | 5.197e-01 | 12/1058 | 0 |
| DH | 2 | 54.60 | 20 | -2.0e-16 | 5.579e-01 | 5.669e-01 | 5.579e-01 | 4.256e-02 | 6.644e-01 | 8/2602 | 0 |
| DH | 2 | 54.60 | 100 | -7.0e-01 | 3.806e-01 | 3.987e-01 | 3.806e-01 | 1.254e-02 | 5.923e-01 | 12/2602 | 0 |
Independent check (scratch, not committed): `lsq_linear(method='bvls')` on ζ `a = 1.5, J = 85` gives the same optimum
(`0.421250`) and the KKT signs are right (min gradient on inactive columns `+0.038`).

## Registered predictions
* POS needs ζ `< 1e−6` at all three levels: failed (best `0.058`). NEG needs ζ `> 1e−2` at `x = 20.09`: met (`0.42`, `0.62`). The expectation written in the proposal (NEG, O(0.1–1) at 20.09, small-but-not-1e−6 at 2.99) held. The one numerical miss: I expected 7.39 to be O(0.1); it is `0.25`–`0.40`, i.e. already O(1).
* The prediction that the pole would carry the load was not tested as stated; what the data show: the pole coefficient in the FULL fit is `0` at every ζ level (NOPOLE equals FULL to all printed digits), although the arithmetic value is `1`.

## Which atoms carry weight (FULL, ζ; NNLS solutions are not unique, the atoms are near-collinear)
* 7–12 active atoms out of 800–2600, none of them the pole or `G`.
* At `x = 20.09, J = 85`: prime atoms `1 − cos(τ log p)` at `p = 3, 5, 2, 7` (scaled weights `0.49, 0.45, 0.37, 0.27`) and Lévy atoms with tiny `u` (`0.007, 0.015`, the `u²‖g′‖²/2` regime). At `x = 54.6`: `p = 3, 5, 7, 2` and `u = 0.01`, plus a mixed `49/48`. At `x = 2.99`: `p = 2` and `u ≈ 0.01–0.07`. Never a `1 + cos` atom for ζ at the large J (the J = 20 runs use a few `+L` and `−M` atoms).
* So the cone reproduces `W` only through "prime atoms at the first few primes + the Laplacian-like small-`u` atoms", and leaves a residual with eigenvalues of both signs (`−2.2 … +2.3` against `‖W‖_F = 25` at 20.09).

## The k(0) deficit
* `k(0) = −5.37 < 0` and `Σ_{n<x} Λ(n)/√n = 0.49, 2.93, 6.51, 12.2` at `x = 2.99, 7.39, 20.09, 54.6`. The archimedean + pole piece alone (A-ONLY, no primes) is already outside the cone: residual `0.018–0.19`, with a negative residual eigenvalue (`−0.3` at 2.99, `−0.76` at 7.39, `−1.2` at 20.09, `−1.6` at 54.6). The cone tries to use the pole there (coefficient `0.16, 0.40, 0.57, 0.70`, rising with `x` towards 1) but cannot compensate the `−|k(0)|·G`.
* This is the obstruction predicted in the proposal: `G − A(u) ≤ G` as forms, so non-negative combinations of Lévy atoms cannot supply a negative multiple of `G`; the pole is rank one and cannot stand in for `G` on a window space of dimension `J`. Adding the prime terms (`−2Λ(n)/√n·A(log n)`) makes it worse, not better, because they are indefinite on the near-null subspace (edge_scan receipt).

## Controls (S2)
* DH at `a = 2`: not PSD (`λ_min = −0.70` at `J = 100`, distance to the PSD cone `1.7%` of `‖W‖_F`); residual `0.38` (`J = 100`), `0.56` (`J = 20`, where DH is still PSD to `2e−16`). ζ at `a = 2`: `0.55`. So DH fails as required (`> 1e−3`), but ζ fails by the same order, and **DH is not separated from ζ**: DH at `a = 1.5` (PSD to `4e−17`) fits at `0.23`, ζ at the same level at `0.42`. The fit residual is not an RH detector.
* RANDCONJ (ζ's `W` conjugated by a fixed random orthogonal `U`; PSD with the identical spectrum): `0.39–0.76` against ζ's `0.06–0.62`. ζ's `W` is somewhat closer to the cone than a random matrix of the same spectrum (about 1.6× at x = 20.09, J = 85; 2.4× at 7.39; 4–11× at x = 2.99), as it must be since it is built from these atoms, but nowhere near inside.

## Reading, and what it does not say
* A candidate `V_x` of the form "non-negative combination of `‖τ_u g − g‖²`, `‖τ_u g + g‖²`, prime and mixed translate norms, and the pole square" does not exist at these levels (atom set: 400 Lévy `u` in `(0, 2a]` plus `u > 2a` (the Gram), every `log n`, every `log(m/n)`, both signs). The Lean door `zeta_ne_zero_of_definite_double` gets no decomposition from this family.
* Mixed atoms `‖τ_{log m} g ∓ τ_{log n} g‖²` equal `2Q[1 ∓ cos(τ log(m/n))]`, a Lévy/prime atom at `u = log(m/n)`; they add no direction beyond the `u` set (they are labelled where they coincide with no grid point). Mixed shifts `log(mn)` (translating by `+log m` and `−log n`) were not included.
* Limits: finite `u` set, finite `J`, `T = 300` truncation; `J = 20` fits are worse than `J = 40 + 30a` (the residual shrinks with `J` but stays `≥ 0.058`). The cone of these atoms is a strict subset of the PSD cone, so this does **not** say `W_x` is not a sum of squares: `W_x` is PSD to the float floor at every level (it has a large near-null subspace). It says the sum of squares is not built from these translate-difference atoms, the structural reason being the near-null subspace (zeros' fingerprint) that no positive-coefficient translate atom is small on.
* Not done: a general SDP (arbitrary PSD atoms) would trivially succeed on `W` itself; the useful question is atoms with a structure other than translates (Hecke/Fourier–Mellin atoms), not run.
