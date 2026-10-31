# golden_cx — proposal (registered 2026-10-31, before any computation)

Tom (plan pasted 2026-10-31): `golden_step_of_comb` asks for monotonicity `W_x(h) ≤ W_{x^φ}(h(·/φ))/φ` (`hcomp_iff`), and
monotonicity is false (`kernel_ineq_not_eventually`). The step needs only `W_{x^φ}(h(·/φ)) ≥ c_x · W_x(h)` with `c_x > 0`.
Compute `c_x` = the lowest generalized eigenvalue of the pair (`W_{x^φ}(h(·/φ))`, `W_x(h)`) on a photon-free window basis.

## Method
- Basis at level x (half-width a = ½ log x): h_j(w) = (1 − (w/a)²)⁴ · cos(T_j w), T_j = jπ/a, j = 0..N−1, even, supported
  in |w| ≤ a; photon-free subspace = null space of the pole-moment vector M₁(h_j) = 2∫₀^a h_j(w) cosh(w/2) dw.
- Stretched windows g_j(w) = h_j(w/φ), level x^φ (half-width φa).
- Forms exactly as `compute/sage/photon_norm/photon_norm.py` / jb_core: ĝ(τ) = 2∫₀^A f cos(τw) dw (Gauss–Legendre,
  2400 nodes), τ grid jb_core.tau_grid (T = 300), kernel m(τ) = Re ψ(¼ + iτ/2) − log π − 2 Σ_{n<X} Λ(n) n^{−1/2} cos(τ log n),
  W(f) = (1/π)∫ ĝ² m + 2 M₁(f)². W_x on the h_j with X = x; W_{x^φ} on the g_j with X = x^φ.
- c_x = smallest eigenvalue of N^T W_{x^φ} N relative to N^T W_x N (scipy eigh, generalized), N the photon-free basis;
  also reported: λ_min of N^T W_x N against N^T G N (G = Gram), to show whether W_x is resolved above the float floor.
- Levels x = e, e²; N = 6, 8, 10, 12, 16, 20.

## Registered predictions
Expected: c_x → 0 as N grows (both forms have near-null directions at the zeros, and the stretch does not map the
near-null space of W_x onto that of W_{x^φ}), i.e. a pure-dilation ladder cannot carry positivity. Verdict:
POS if c_x ≥ 1e−3 at every N at both levels (then `W_{x^φ}(h(·/φ)) ≥ c_x W_x(h)` is the Lean target); NEG if c_x < 1e−6 at
the largest N at either level, or if W_x is not resolved above the float floor (λ_min(W_x|N, G) < 1e−9) so that c_x is not
defined; MIXED otherwise. Cap 30 min. NEG ⇒ LIVE_PROOF §8 the same day.
