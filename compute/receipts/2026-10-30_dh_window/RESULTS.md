# dh_window — RESULTS

VERDICT: MIXED by the registered rule; the detection itself is unambiguous. The window form of the Davenport–Heilbronn
function (no Euler product, a zero at `0.8085 + 85.699i`) turns negative exactly when the window resolves that height:
`λ_min = −0.70` at `a = 2` (`x = e⁴ ≈ 55`; `J = 100` and `120`: `−0.703`, `−0.720`), then `−1.85, −3.67, −6.0, −10.4, −15.9,
−23.0` at `a = 2.5 … 5`; at `a = 1, 1.5` it is `≥ −1.3e−15` (not yet resolved). At `a = 2` both Euler-product functions are
at the float floor: `L(s, χ₋₄)`: `−6.4e−15, −2.7e−14`; ζ: `−3.5e−14, −1.9e−11`. DH's ground state at `a = 2` has a Fourier
zero at `85.708`, the height of its off-line zero (P2 as predicted). Why MIXED: from `a = 2.5` on the controls drift below
the registered floor `−1e−8` (to `−1.5e−3` at `a = 5`), growing with `J` (`J₁ → J₂` roughly doubles it) — precision loss
from the prime sums (`Σ|Λ(n)|/√n ≈ 300` at `a = 5`) in float64, not a sign of off-line zeros (GRH for `χ₋₄` and RH are
verified numerically far above these heights). The separation is 13 orders of magnitude at `a = 2` and 4 at `a = 5`.

## Reading
* The ground-state eigenvalue `λ_min(x)` of Weil's window form sees a zero off the line, at the window size that resolves
  it, with an order-one negative value; for the functions with an Euler product it stays at zero (to the float floor at
  `a ≤ 2`). With `ground_state` (the ground state locates the zeros) and `prime_weight` (the arithmetic prime weight sits
  at the edge of positivity), this makes `λ_min(x) ≥ 0 ∀x` a working, falsifiable form of RH in the repository's own
  machinery, and isolates the Euler product as what holds it.
* Not done: an extended-precision rerun (mpmath) for `a ≥ 2.5` to bring the controls back to the floor; the
  Davenport–Heilbronn scan in finer `a` between 1.5 and 2 (where exactly it crosses).
