# kerr_235 — proposal (registered 2026-10-31, before any computation)

Tom: "2,3,5 is one kerr everthing else transfer orbots pro grade retro". Read as an induction on the photon-free form
(`F = W − 2M₀M₀ᵀ` restricted to `M₀(g) = 0`, receipt photon_norm): a base cell made of the places {∞, 2, 3, 5} (every
prime power of 2, 3, 5), and a transfer adding the primes 7, 11, 13, … one at a time, each entering as the pair
`e^{+iτ log p}` (prograde) + `e^{−iτ log p}` (retrograde) = `2cos(τ log p)` in the kernel. The Lean side is
`intake/raw/plans_2026-10-31/transfer/Transfer.lean` (base + transfer ⇒ leaf; open goal: windows wider than the old level).

## Method
Harness exactly as `compute/sage/photon_norm/photon_norm.py` (jb_core `window_basis`, `tau_grid`, `form_matrix(pole=False)`,
kernel `Re ψ(¼ + iτ/2) − log π`, von Mangoldt over `n < x`, `J = 40 + 30a`, float64), levels `x = e^{2a}`,
a ∈ {0.5476, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0} (x = 2.99 … 54.6). For a set of primes S the restricted comb keeps
`Λ(n)` only for `n` a power of a prime in S. `λ_free(S, x)` = least generalized eigenvalue of the photon-free pencil.
- **A (the cell):** S = {2, 3, 5} at every level.
- **B (the transfer):** at every level, S_P = {primes ≤ P} for every prime P from 5 up to the largest prime `< x`
  (the last S_P is ζ's full comb). Report the first (x, P) with `λ_free < −1e−9`, if any.

## Registered predictions
A: NEG expected — removing the primes ≥ 7 is far from the arithmetic weights (edge_scan: positivity only at `λ = 1 ± 1e−10`
for a uniform scaling), so the cell alone should go negative once a level admits 7 (x > 7). B: the full comb is positive
(photon_norm); intermediate S_P with P < largest prime are expected negative at the higher levels (same reason).
Verdict: POS if A holds at every level (`λ_free ≥ −1e−9`) and every S_P in B holds; NEG if A fails at some level with
`λ_free < −1e−6`; MIXED otherwise. Cap 30 min. NEG ⇒ LIVE_PROOF §8 the same day.
