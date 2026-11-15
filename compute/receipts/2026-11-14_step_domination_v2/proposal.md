# step_domination_v2 — proposal (registered 2026-11-14, before any computation with the new basis)

Tom: "did you make a mistake or is something up with c7", "fix it and prove". This is the rerun of M2′ of
`2026-11-14_step_domination` (verdict INCONCLUSIVE: its control C7 failed) with a window basis that can converge. The first
run stays as it is. M1 (the pointwise map) is not rerun; H1 and H2 are taken from it.

## What is known from the first run (seen before this registration)
The tapered basis `cos(2πkw/L)(1 − (2w/L)²)²` gives photon-free least eigenvalues at levels 2 and 3 that decrease toward
`widen_budget`'s `0.5470` and `9.451·10⁻⁴` like `0.45/N` (sizes 24 to 96: `0.5651 … 0.5518`, `1.404 … 1.034 (·10⁻³)`): every
window of that basis vanishes to second order at the edge, the minimiser does not (`widen_budget` used Legendre polynomials on
the window, which do not vanish there). The step form's least eigenvalues at `ε = 1/2` were `−0.365, −0.663, −0.831`
(`n = 2, 3, 4`), stable to three digits; `κ_2 ≈ 2·10⁻⁶`.

## The change
Basis of level-`(n+1)` windows, size `N`: the box `1_{|w| ≤ L/2}` and `cos(2πkw/L)(1 − (2w/L)²)²`, `k = 0 … N−2`; `N = 24, 36,
48`. The box's transform `2 sin(τL/2)/τ` decays like `1/τ`, so the one entry box–box is not taken from the symbol integral
but from the form itself: `W_x(box_h) = 2(4 sinh(h/2))² + (2/π)∫₀^∞ (1 − cos 2hτ) archKernel(τ) τ⁻² dτ − 2Σ_{m≤x} Λ(m) m^{−1/2}
(2h − log m)₊`, the integral by the trapezoid rule to `τ = 2000` plus the two tails by quadrature; for the stretched lower
form, `λ·W_n(box_{h/λ})`. Every other entry as in the first run (symbol integrals to `τ = 2000`, step `0.005`).

## Measured (as M2′ of the first run)
For `n = 2, 3, 4` and the three sizes: the least eigenvalue relative to the Gram matrix of the level-`(n+1)` form (all
windows, and photon-free), of the stretched level-`n` form, of the step form `W_{n+1} − (1−ε)W̃_n` at `ε = 1/2, 1/10`, and
`κ_n = sup{c ≥ 0 : A − cB ⪰ −10⁻⁹ G}`.

## Hypotheses and decision rules
* **H3′ (unchanged):** at `n = 2` and `n = 3` the step form's least eigenvalue at `ε = 1/2` is negative at every size.
  Registered expectation: yes, within `0.01` of the first run's values; `κ_2` below `10⁻⁵`.
* **VERDICT:** NEG if H3′ holds and the controls pass (with H1 of the first run); POS if for `n = 3` or `4` the least
  eigenvalue at `ε = 1/2` is `≥ 10⁻³` at every size; INCONCLUSIVE otherwise or if a control fails.

## Controls
* **C7 (the first run's tolerance, unchanged):** at `N = 36` the photon-free least eigenvalue at level 2 within `0.005` of
  `0.5470`, at level 3 in `[9.3·10⁻⁴, 1.2·10⁻³]`; the full form at level 3 nonnegative. Reported also at `N = 24, 48`.
* **C5′:** Gram matrix (box included: box–box `= L` exactly, the others by Plancherel on the grid) against direct
  integrals, all entries except box–box: `10⁻⁸`.
* **C8:** the box's archimedean integral at `h = log 3/2` against an independent mpmath evaluation (different split point):
  `10⁻⁸`; and `W_3` of the box against the first run's symbol route with the tail added by hand is not required.
* C1–C4 of the first run are properties of the kernels and are not repeated.

## Disclosure
The first run's numbers above were seen. Nothing has been computed with the box in the basis. The new basis is not nested
with the old one, so its values need not be below the old ones at equal size.
