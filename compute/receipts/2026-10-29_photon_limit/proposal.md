# exp_photon_limit — proposal (written before any form is computed; 2026-10-29, 13:22 EDT)

Brief (Tom, 2026-10-29: "so go try it"): test Route 1, "positivity transport", on the photon target η₀:
L(η₀) = ζ(s)·L(s, χ₋₃) = ζ_{ℚ(√−3)}. Each finite Brandt level gives a positive form; positivity is closed under limits; if
the Weil form of ζ_K is the limit of the level forms, Weil positivity for ζ_K follows. Measured so far (positive_chase): the
η-row truncated forms Q^(X) are PD at 20 levels and converge to Q_η on fixed spans.

## 0. What was looked at before writing this (data inspection only, no form computed)
- The cached rows `.../openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz` (p = 5003, 20021, 50021; NMAX 7560,
  34275, 214419) hold the photon row: `G[0][0]` (r = 0, the trivial character of Pic(O₆) on the three CM cells), and its
  Fricke duals `D_f{0,1,2}_r0`. **All three duals equal G[0][0] exactly** (the trivial-character sum Σ_{a,b} θ_ab does not
  depend on the swap of cells): the photon row is Fricke-self-dual, its dual starts at n = 1 (N₁ = 1), not at N₁ ≈ p/108.
- brandt_rows RESULTS.md step 1: on the window n < N₀ the row is G₁/6 = the class-sum theta of disc −108, and
  Σ G₁(n)/6 n^{−s} = ζ_K(s)·(1 + 2·4^{−s})·(1 − 3^{−s} + 3·9^{−s}) there (not ζ_K). Off the window it carries the
  Eisenstein ("photon") vector with weight 216/(p − 1) plus a cusp part.
- No class-level photon rows exist on disk (positive_chase's `pB_rows.sage` saved only the η row S and its dual D).

## 1. Objects (centre ½; spans and normalisation exactly as `compute/sage/link5/l5core.py` / positive_chase `pcore.py`)
Spans: `cos` (16 cosines × bump) and `thesis` (6) on |w| < a, a ∈ {(log 46)/8, (log 46)/4, (log 46)/2} (the fixed supports of
positive_chase T-C); eigenvalues generalised against A0 (L²-orthonormal). A(t)_kl = ∫ g_k(w) g_l(w + t) dw.
- **Q_K** (target, Tom's): Σ over the zeros of ζ_K of ĝ_k(γ)ĝ_l(γ) =
  arch₃ − 2·comb_K + P, arch₃ = arch108 + log(3/108)·A0 (same Γ_ℂ(s), conductor 3),
  comb_K = Σ_{n < e^{2a}} Λ_K(n) n^{−1/2} A(log n), Λ_K(n) = Λ(n)(1 + χ₋₃(n)),
  P = 2 v vᵀ, v_k = ĝ_k(±i/2) = ∫ g_k(w) cosh(w/2) dw (poles of Λ_K at s = 0, 1, sign +).
  Reported: the full Q_K, Q_K − P (no pole terms) on the whole span, and Q_K restricted to the pole-free subspace v^⊥.
- **Q_η₀** (the row's own limit, by analogy with Q_η = arch108 − 2comb_η): arch108 − 2·comb_η₀ + P with comb_η₀ from the
  log-derivative of Σ (G₁/6)(n) n^{−s} on the window. If the two correction factors are self-dual with conductors 4 and 9
  (they look it: 1 + 2·4^{s−1} = (4^s/2)(1 + 2·4^{−s})), Q_η₀ − Q_K = Σ over the on-line zeros of the factors (PSD).
- **Q0^(X)** (level forms, photon row): pcore's Q^(X) = arch_p − comb_S − log N₁·A0 − I_X[G_D] with S = D = G[0][0], N₁ = 1.
- Normalisation check: Σ over the zeros of ζ (PARI `lfunzeros`, first ones cross-checked with mpmath `zetazero`) and of
  L(χ₋₃) (PARI `lfunzeros`) of ĝĝ against arch₃ − 2comb_K + P, on a few test functions, to a few digits.
- Ramanujan-only bound (part 4): λ_min(arch + P) − Σ_n 2·deg·log q·n^{−1/2}·‖A(log n)‖ (A0-metric operator norm, deg 2,
  |α| ≤ 1 per prime: the only arithmetic input is |λ_q| ≤ 2, i.e. the Ramanujan bound), on the full span and on v^⊥.

## 2. Predictions (registered)
- **Tom's POS**: every finite step PD on the pole-free subspace and converging to Q_K (relative error decreasing to < 1 % on
  fixed spans). **NEG**: either fails.
- **Mine: NEG on convergence, POS on positivity (for a trivial reason).**
  (a) Q_K is PD on all six spans (ζ_K's low zeros are on the line; this is known) and the zero sums reproduce
      arch₃ − 2comb_K + P to ≥ 4 digits.
  (b) The photon row is Fricke-self-dual (N₁ = 1), so nothing cancels the level's conductor: Q0^(X) − Q_K contains
      log(p/108)·A0 + log 36·A0 + Γcorr + (the second, n^{−3/2}-weighted, copy of the prime side); ‖Q0^(X) − Q_K‖/‖Q_K‖ grows
      like log p (estimate ≥ 50 % at 5003 and increasing), it does **not** decrease to < 1 %. Same against Q_η₀.
  (c) Q0^(X) PD at every level and span on v^⊥ (and on the full span), because +log p·A0 dominates: positivity holds and
      converges to nothing; its λ_min grows like log p.
  (d) Q_η₀ − Q_K is PSD (the local factors' zeros are on Re s = ½), so even a level sequence converging to Q_η₀ would not
      converge to Q_K.
  (e) Ramanujan-only: certifies Q_K at a = (log 46)/8 (only n = 2 in the sum), probably at /4, fails at /2 on the cosine
      span (16 cosines resolve the prime sum; as brandt_sos, the free range ends near X_Deligne).
  (f) Fallback "truncation → limit" (rK cut at X): for compact support |w| < a the prime side only sees n < e^{2a}, so the
      truncations are stationary for X ≥ e^{2a} (46 at the largest support): trivial convergence, carries no information.
- Shrink rule: if a level's rows do not converge at X = 3.5 (half-row change > 1e−6 relative), report X = 4 and 5 instead;
  if PARI zeros take > 5 min, cut T. No class-level photon rows are built unless the three cached levels finish by 13:50.
