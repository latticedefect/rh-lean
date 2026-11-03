# VERDICT: the (2,3,n) ladder in the Selberg trace formula — the order-n elliptic term as n -> infinity (2026-11-02)

Tom: "which groups", "yeap". Numerics only, `/usr/bin/python3 -I` (`elliptic_limit.py`, `pointwise.py`, `richardson.py`; outputs
`*_out.txt`; digamma/zeta from `../magic_weil/magic_core.py`). Prediction stated in chat before running: the order-n elliptic term
tends, after a log n renormalisation, to a purely archimedean (local) kernel, with no zeta'/zeta; zeta enters the n = infinity rung
only through the spectral side (eigenvalues accumulating into the continuous spectrum and the scattering phase).

Order-n elliptic contribution (one elliptic point of order n, test function h even):
E_n(h) = Int h(r) K_n(r) dr,  K_n(r) = Sum_{k=1}^{n-1} cosh((pi - 2 pi k/n) r) / (2 n sin(pi k/n) cosh(pi r)).

**Result (exact to the extrapolation error, 5e-11 at r = 0 .. 9e-8 at r = 12, Richardson on n = 2e4, 4e4):**

    lim_{n -> inf} [ K_n(r) - (1/pi) log n ] = -(1/pi) [ Re psi(1/2 + i r) + log(2 pi) ] = -(1/pi) Re (Gamma_C'/Gamma_C)(1/2 + i r),

with Gamma_C(s) = 2 (2 pi)^{-s} Gamma(s), the archimedean factor of a complex place. The divergence is (1/pi) log n, i.e.
2 g(0) log n on test functions (fit: ratio 2.00000 for 12 families).

* No zeta'/zeta: the limit kernel is purely archimedean pointwise (no prime oscillation). The first-pass functional regression
  (`elliptic_limit.py`) was not sharp (residual 3.8e-4 with or without a zeta'/zeta(1+2ir) column, coefficient 0.07); the
  pointwise limit settles it. Prediction confirmed.
* The point Tom's ladder lands on is s = 1/2 + i r, the critical line, with the complex Gamma factor; the cusp of PSL2(Z) itself
  carries psi(1 + i r) in its local term and zeta only through phi'/phi(1/2 + i r) = 2 Lam'/Lam terms on Re = 1 (Lax–Phillips,
  von Koch). So approaching the cusp along (2,3,n) gives the critical-line archimedean factor, not the Re = 1 one.
* Not computed: the spectral side of (2,3,n) (eigenvalue accumulation, where zeta would have to enter), the hyperbolic terms,
  and the arithmetic restriction (Hecke operators exist only for Takeuchi's finitely many n). Whether this identity is classical
  was not checked against the literature. Lean: plausible (a Riemann sum of 1/sin plus the digamma series), not attempted.

## Corrections (2026-11-03, from `../../plans_2026-11-03/triangle_geometric/NOTES.md`)
* The limit −(1/π)[Re ψ(½ + ir) + log 2π] is NOT −(1/π) Re Γ_ℂ′/Γ_ℂ(½ + ir): Γ_ℂ′/Γ_ℂ = ψ − log 2π, so the two differ by
  (2/π) log 2π. The Lean statement (`ellipticKernel_limit`) and the numerics agree; only the verbal identification above was wrong.
* `ellipticKernel` is twice the Selberg elliptic term (Hejhal / Iwaniec normalisation; checked by the h = 1 integral and the
  cone-point heat constant), so in the trace formula the divergence is g(0) log n, not 2 g(0) log n.
