VERDICT: NEG — the photon-row level forms do not converge to Q_K: Q0^(X) = Q_η₀ + log(p/108)·A0 + C with C a fixed matrix that does not depend on p, so the distance to Q_K grows like log p (cosine L/2: 1.40 → 1.73 relative, 5003 → 50021). Each step is PD on the pole-free subspace at all 8 levels, but only because the +log p·A0 term dominates, and the forms are not a convergent sequence. The fallback "truncation → limit" fails as well: the truncated forms of ζ_K are indefinite at L/4 and L/2 until the cut reaches the last prime the support sees.

Proposal: `proposal.md` (13:22 EDT, commit 064a767, before any form was computed). Numbers: `tables.md` (T1–T5), `data/*.json|log`.

## (1) Target Q_K = Weil form of ζ_{ℚ(√−3)}: built, normalisation verified, PD on v⊥
- The objects. Spans are pcore/l5core's `cos` (16) and `thesis` (6) on |w| < a, with a = (log 46)/8, /4, /2 (the fixed supports of positive_chase T-C).
  Q_K = arch₃ − 2·comb_K + P, where arch₃ = arch108 + log(3/108)·A0 (Γ_ℂ(s), conductor 3), Λ_K(n) = Λ(n)(1 + χ₋₃(n)), and
  P = 2vvᵀ with v_k = ĝ_k(i/2) (the poles at s = 0, 1, sign +).
- The normalisation check. We summed ĝ_kĝ_l over the zeros of ζ (649) and of L(χ₋₃) (823) up to T = 1000 (PARI `lfunzeros`). For ζ, the first 10 zeros equal mpmath `zetazero` exactly. The sum agrees with the formula to a relative error of **4e−14 … 7e−12** on all six spans, for all 22 test functions (T = 500 gives the same). So the factor 2, the sign of the pole term, the conductor and Γ_ℂ are all confirmed.
- Eigenvalues (T1):
  - Full Q_K is PD: λ_min = 0.057 / 0.067 (L/8 cos / thesis), 2.9e−6 / 4.6e−6 (L/4), and 2.3e−9 (L/2 thesis).
  - L/2 cos reads −3.8e−13, which is at the float floor. The span is ill-conditioned; the zero-sum Gram matrix is PSD by construction.
  - Restricted to v⊥ (ĝ(±i/2) = 0): 1.70 / 1.75, 0.017 / 0.028, and −1e−13 (floor) / 1.8e−7.
  - Q_K − P (no pole terms) on the whole span has exactly 1 negative eigenvalue (−1.6 … −9.8), in the pole direction. The exception is L/2 cos, which shows 2, the second at the floor.
- **The photon row's own limit is not ζ_K.** On the window, the row is ζ_K·(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}) (brandt_rows; the gate holds again at all 5 class levels built here). The two factors are self-dual, with conductors 4 and 9, so the row's limit Q_η₀ = arch108 − 2comb_η₀ + P is a genuine Weil form with conductor 108.
  Q_η₀ − Q_K equals the sum over the factors' zeros, which lie on Re s = ½ (γ = π(2k+1)/log 4 and ±(atan√11 + 2πk)/log 3). This identity holds to 7e−14 relative. The difference is PSD, with λ_min 3.58 / 1.81–2.0 / 0.011–0.28 (L/8 / L/4 / L/2). So even exact convergence to the row's own limit would miss Q_K by that fixed positive form.

## (2) Photon-row level forms: they exist in the data and were built
- The cached rows `rows_<p>.npz` at 5003, 20021 and 50021 contain the photon row `G[0][0]` (trivial character on the three CM cells).
  Its Fricke duals `D_f{0,1,2}_r0` are **identical to it**: the trivial-character sum Σ_{a,b}θ_ab does not see the cell swap. So the dual series starts at n = 1 (N₁ = 1), not at N₁ ≈ p/108 as for η.
- I built photon rows at 1013, 1571, 1889 (n ≤ 12000) and 3011, 10007 (n ≤ 40000) with `pl_rows.sage`, using the same CM cells as pB_rows. The window gate passed at every level, and each build took ≤ 3 s.
- Q0^(X) = pcore's Q^(X) with S = D = G[0][0]. It does not depend on X: the change between X = 2.5, 3, 3.5 and 5 is ≤ 1e−15. The half-row change is ≤ 1e−15.
- The η-row control, run through the same code on the same cached rows, reproduces positive_chase:
  - λ_min = 3.165e−4 (5003, cos L/2, X = 3.5).
  - X = 5 negatives −2155 (cos L/2) and −6.111 (cos L/4).
  - Rel. distance to Q_η decreases: cos L/2 14.8 % (5003; cached rows not converged, half-row 3e−3) → 2.75 % → 2.54 %; thesis L/2 0.58 → 0.18 → 0.01 %.

## (3) Convergence: NEG. Positivity on v⊥: holds at every step, for a trivial reason
- At every level with N₀ > e^{2a}, **Q0 − log(p/108)·A0 is the same matrix to all printed digits** (T2, last column). Its relative distance to Q_η₀ is 0.191 / 0.301 / 0.503 / 0.710 / 0.795 / 3.034 on the six spans, identical at 5003, 10007, 20021 and 50021.
  The A0 coefficient of Q0 − Q_η₀ grows by exactly log(p₂/p₁): cos L/8 gives 3.581 → 4.968 → 5.884, with steps 1.387 and 0.916, against log ratios of 1.387 and 0.916. Nothing in the row, neither the photon (Eisenstein) part nor the cusp part beyond the window, changes the form on these spans.
- Relative distance to Q_K, from 5003 to 20021 to 50021:
  - cos L/8: 1.64 → 2.00 → 2.23
  - cos L/2: 1.40 → 1.60 → 1.73
  - thesis L/4: 117 → 150 → 172

  To Q_η₀: 0.46 → 0.69 → 0.84 (cos L/8). Every one of these **increases** with p. Tom's bar (decreasing to < 1 %) fails on every span.
- Positivity: Q0 restricted to v⊥ is PD at all 8 levels × 6 spans. λ_min on v⊥ is 4.2 … 11.5 and grows with log p, for example cos L/8: 7.53 (1013) → 11.43 (50021).
  The full Q0 at L/2 is indefinite at 1013, 1571, 1889 and 3011 (1 negative: −4.25 … −0.69) and at 5003 cos (−0.0196). It is PD from 10007 on. The negative direction is the pole direction, and it is pushed up by the growing log p·A0.
- Predictions: mine (b, c, d) held, (a) held, and the "≥ 50 % at 5003" estimate held (140 % on cos L/2). Tom's POS: positivity on v⊥ held; convergence refuted.

## (4) Ramanujan alone: certifies only where there is nothing to certify
- B is the prime side's worst case under |α_q| ≤ 1, degree 2: B = 2·Σ 2 log q·q^{−k/2}·‖A(k log q)‖_{A0}. The values are B = 0.98 (L/8), 4.8 (L/4) and 21.6 (L/2), against the true margins of Q_K on v⊥ of 1.7, 0.017–0.028 and ~0.
- Results for Q_K (T4):
  - On v⊥ the certificate holds at L/8 only (0.72 / 0.77). There the true prime sum is empty (Λ_K(2) = 0, since 2 is inert), so arch₃ alone is the form.
  - It fails at L/4 by −4.5 and at L/2 by −22 to −23.
  - On the full span it fails everywhere (−0.9 … −23), because arch₃ + P is itself indefinite at L/4 and L/2.
  - For Q_η₀ on v⊥ it holds at L/8 (4.3) and fails at L/4 (−0.9) and L/2 (−18 to −19).
- For the level forms, with the S side Ramanujan-bounded and the D side kept as computed, the certificate holds at L/8 and L/4 at every level. At L/2 it fails, with a deficit that shrinks by exactly log(p₂/p₁): cos −5.79 (1013) → −1.84 (50021).
  It would pass at L/2 once log p has grown by about 2 more (p ≳ 3e5). That is the log p·A0 divergence again, not arithmetic. Same conclusion as brandt_sos: the free range ends inside the Deligne range, and positivity at real supports comes from cancellation across primes.

## Fallback "truncation → limit" (T5): NEG
For compact support the prime side only sees n < e^{2a}, so the truncations Q_K^(X) are stationary (= Q_K exactly) once X ≥ e^{2a}. Before that, the finite steps are **not** PD:
- L/4: indefinite up to X = 3 (λ_min −0.126, then −0.0068); exact from X = 4.
- L/2: indefinite for every X ≤ 27 (λ_min −1.43 … −0.10 cos, −1.41 … −1.2e−4 thesis), including on v⊥.
  At X = 31 the form is within 1.2 % (cos) and 14.7 % (thesis) of Q_K and at the limit's own value (float floor / 2.2e−9). From X = 37 on it is exactly Q_K.

So in this form the "limit of positive forms" has no positive finite steps. Positivity appears only at the end, once every prime the support sees is included.

## What it means
Route 1 as stated, "the Brandt level forms of the photon row converge to the Weil form of ζ_K", fails for a structural reason, not a numerical one. The trivial-character row is Fricke-self-dual, so the level conductor log(p/108) is never cancelled by a shifted dual. For η that cancellation is what makes Q^(X) → Q_η.
The level forms are PD (on v⊥) by an amount that grows like log p, so they converge to nothing. Removing the log p·A0 by hand leaves a fixed form C + Q_η₀ that is 19–300 % away from Q_η₀. That form is in turn a fixed PSD amount (the local factors at 2 and 3) away from Q_K.
For the photon there is no η-like level family here whose limit is ζ_K's Weil form. The η-row transport remains the only measured convergence (positive_chase), and it rests on observed, not constructed, positivity.

## Could not build / shrunk
- No η control at the five class levels: only the photon row was built there.
- 5003 uses the cached 7560-row file. That is enough for the photon (half-row 1e−16) but not for the η control's cos L/2 (half-row 3e−3).
- PARI `lfunzeros(lfuncreate(x^2+x+1), 200)` returned 185 zeros of ζ_K against 79 + 114 = 193 from the two factors (it appears to drop close pairs). The check uses the two factor lists, which reproduce the formula to 1e−13.
- The class levels were built under the proposal's rule (cached levels done before 13:50). Which levels to use (1013, 1571, 1889, then 3011 and 10007 once the rows turned out to take seconds) was not registered by name.
