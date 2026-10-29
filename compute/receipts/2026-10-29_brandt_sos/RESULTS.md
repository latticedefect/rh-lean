VERDICT: MIXED — the YMClosure Dirichlet-form identity transfers exactly to the Weil operator at a Brandt level (P(g) is d-reversible with constant row sum r and, for every unimodal g ≥ 0, nonnegative off-diagonals — a proof, §1 of the proposal, confirmed with 0 negative entries), but the certificate is an exact restatement of positivity: beyond X_free = e^{2a} ≈ 6–19 it needs a cusp gap equal to ≥ 99.5 % of the true gap at X = 100, Cheeger supplies 10–24 % of it, and no certificate range ever passes the Deligne-bound range.

Proposal: `proposal.md` (10:52 EDT, commit e640e5b, before any computation). Levels 101 (H = 9), 167 (15), 389 (33), 1009 (84);
5003 skipped (the registered rule: its Brandt matrices to n = 100 did not finish in 3 min — killed after B(41) at 180 s).
g = h * h̃ with h ∈ {fejer, rcos, bump} (positive type, unimodal), osc (positive type, g changes sign), and the control g_bad
(not positive type); 92 supports X = e^{2a} in [1.2, 100] (thresholds are the first failing scan point, resolution ≈ 5.6 % in X;
the proposal said bisection — a fine scan was used instead). Every number is in `data/run_<p>.json`, `data/thresholds_*.json`,
`tables.md`.

## Normalisation checks: all PASS
- Sage conventions: `BrandtModule(p).hecke_matrix(n)` has nonnegative integer entries, **rows** sum to σ₁(n) (no transpose),
  d_i B_ij = d_j B_ji exactly with d = 1/w (`monodromy_weights`), at every n ≤ 100 at all four levels; the Hecke recursion equals
  the directly computed B(4), B(8), B(9), B(25); primitive counts A_m = B(ℓ^m) − B(ℓ^{m−2}) ≥ 0 for every ℓ^m ≤ 100
  (`data/brandt_checks_<p>.json`).
- (N1) charpoly B(ℓ) = (x − ℓ − 1)·charpoly(T_ℓ | S₂(Γ₀(p))) exactly for every prime ℓ ≤ 47 at 101, 167, 389, 1009 (registered at
  11, 37, 101; 11 and 37 are covered by N2's Brandt check). At 11 and 37 the cusp eigenvalue(s) of P(g) equal P_f(g) (ℓ = N term
  removed) computed from a_n of 11a1 / 37a1 to ≤ 5e−16.
- (N2) Σ_γ ĝ(γ) over PARI `lfunzeros` (T = 120; 121 / 144 zeros) vs A − 2P_f, rcos, X = 8, 20, 50: relative error 1.2e−6, 3.4e−6,
  1.7e−6 (11a1, zero sums 1.0e−3 … 2.9e−5) and 9.7e−10, 1.1e−10, 2.3e−11 (37a1, zero sums 1.42, 2.00, 2.61). So 𝒲 = A·I − 2P with
  A = log(p/4π²) + 2[−γ_E + ∫₀^∞ (1 − g)/(eˣ − 1)] (g(0) = 1) is the right operator; factor 2 and sign confirmed. ℓ = p: included
  via a_N at 11 / 37; never occurs at 101 … 1009 (X ≤ 100 < p).
- (N3) min_f W_f > 0 at every positive-type g, every X ≤ 100, every level (smallest 5.3e−4: 101 rcos X = 100) — GRH on these test
  functions, and a consistency check of the normalisation.

## (i) Sign of A − 2r: positive up to X_free, then negative (a gap is needed) — as predicted, X_free larger than predicted at 1009
X_free (first X with A < 2r): fejer 6.44 / 7.61 / 10.07 / 13.33, rcos 8.51 / 10.07 / 13.33 / 18.65, bump 6.81 / 8.00 / 10.65 /
14.09 at 101 / 167 / 389 / 1009 — growing with log p (A = log p + const). Registered range [3, 12]: held at 101, 167, 389; 1009 is
above (13.3 – 18.6). At X = 100, A − 2r = −8.2 … −15.0 (r = 5.5 / 7.2 / 7.7 for rcos / bump / fejer; A = 0.44 … 2.84).

## (ii) Off-diagonal sign: POS for unimodal g (proved, confirmed); negative as soon as g has a sign change inside the support
- fejer / rcos / bump: **0 negative off-diagonal entries** at every X ≤ 100 and every level (min entry 0 — pairs with no edge).
  This is the registered derivation: P(g) = Σ_ℓ log ℓ Σ_m c_m(ℓ) A_m with A_m the primitive-ideal counts and
  c_m ≥ ℓ^{−m} g(m log ℓ)·ℓ/(ℓ + 1) ≥ 0 when g ≥ 0 is non-increasing on [0, ∞).
- osc (positive type, g < 0 on part of [0, 2a]): negative off-diagonals from X = 2.78 at every level (the first scan point with
  g(log 2) < 0). g_bad (decreasing, ≥ 0): 0 negative entries.
- Row sums constant to ≤ 4.4e−15, r equal to Σ log ℓ g(k log ℓ)(1 + ℓ^{−k}) to ≤ 3.6e−15; reversibility defect ≤ 1.2e−16; the identity
  xᵀG𝒲x = (A − 2r)Σ d_i x_i² + Σ_{i<j} 2 d_i P_ij (x_i − x_j)² holds to ≤ 3.6e−14 relative (constant checked: 2·(½Σ_ij) = Σ_{i<j}·2).

## (iii) Needed gap vs actual gap vs combinatorial bound: NEG
- The identity makes "needed (2r − A)/2 ≤ λ₁" equivalent to min_f W_f ≥ 0, so λ₁ ≥ needed everywhere (N3). The margin is thin:
  λ₁ − needed = min W_f / 2, and at X = 100 needed/λ₁ = 0.995 – 1.000 over the 12 (level, h) cases (e.g. 167 rcos: 4.981 vs 4.981; 1009 rcos: 4.081 vs 4.099).
- Cheeger h²/(2D) is 10 – 24 % of the needed gap at X ≥ 16 (exact h at 101, 167: 0.109 – 0.135; sweep-cut h at 389, 1009 — an
  optimistic number — 0.102 – 0.243); at X = 100: 1.013 vs 7.481 (101 fejer), 0.583 vs 4.981 (167 rcos), 0.509 vs 4.558 (389 rcos),
  0.440 vs 4.081 (1009 rcos). The trivial bound (λ₁ ≥ 0, the YMClosure argument) gives nothing past X_free.
- Prediction "Cheeger ≲ r/8": held (Cheeger/r = 0.080 – 0.132 at X = 100).

## (iv) Where the certificate is free and where it stops: NEG against the registered POS bar
- Free (trivial gap) exactly for X ≤ X_free: **beyond** the empty-prime-sum range X < 2 (X_free = 6.4 – 18.6), but **inside** the
  Deligne range: X_Deligne (first X with A < 4Σ log ℓ |g| ℓ^{−k/2}) = 6.81 / 9.01 / 7.20 (101 fejer / rcos / bump), 8.51 / 10.65 /
  8.51 (167), 11.27 / 14.90 / 11.27 (389), 14.90 / 20.85 / 15.76 (1009); X_D/X_free = 1.04 – 1.12. At small X the Hecke-trivial
  bound (weight (1 + ℓ^{−k}) log ℓ) and Deligne (2ℓ^{−k/2} log ℓ) are close for ℓ = 2, 3, so the two ranges nearly coincide.
- Cheeger extends the free range by at most one scan step: X_Ch = X_free in 8 of 12 (level, h) cases, otherwise one step
  (101 fejer 6.81, 167 fejer 8.00, 167 bump 8.05, 389 rcos 14.09); **X_Ch ≤ X_D in every case** (equal at 101 fejer), and
  X_Ch/X_free does not grow with p (1.00 – 1.06).
- The actual positivity (min W_f ≥ 0) holds to X = 100 at every level for every positive-type g: far beyond X_D. What carries it
  is cancellation of P_f across primes (max P_f stays ≈ 0.5 – 1.4 while r grows to 5.5), i.e. a near-extremal spectral gap of the
  weighted Brandt graph, not anything the Dirichlet form or an expansion bound sees.

## Controls
- (a) Random d-reversible reweightings (same edge support, same row sums, u ~ U[0.5, 1.5], 20 draws, fejer and rcos only — bump
  not run): identity holds (≤ 7e−15); some draw is indefinite on the cusp space from X = 9.52 / 12.6 / 19.7 / 36.5 (fejer) and
  12.6 / 17.6 / 27.6 / 57.1 (rcos) at 101 / 167 / 389 / 1009, while the arithmetic 𝒲 stays positive to 100 (at X = 100: random min
  margin −0.40 … −3.91 against arithmetic min W_f 0.0005 … 0.036). As registered: the identity, the support pattern and the row sums
  do not give the gap; the arithmetic does. (The random first-indefinite X grows with p — larger graphs average the noise.)
- (b) g_bad = (1 − (x/2a)²)₊ (ĝ changes sign; g ≥ 0 decreasing so P ≥ 0 off-diagonal): 𝒲(g_bad) is indefinite on the cusp space
  from X = 3.68 / 3.89 / 4.35 / 5.75 (min W_f −0.87 … −1.66 over the scan); the certificate (trivial and exact Cheeger) stops at
  3.11 / 3.29 / 3.89 / 4.60, before; **0 soundness violations** (as it must: the identity is exact).

## What it means
The Brandt-module Weil operator has exactly the YMClosure structure (nonnegative reversible kernel with constant row sum — for every
unimodal positive-type g, by a two-line argument with primitive ideal counts), so 𝒲(g) ⪰ 0 on the cusp space ⟺ Dirichlet energy
≥ (r − A/2)‖x‖²_G, a weighted-graph Poincaré inequality. That is a reformulation, not a source of positivity: once the prime sum
has weight (X ≳ 6 – 19, growing like log p) the inequality needed is essentially the whole spectral gap (≥ 99.5 % at X = 100), the
best combinatorial bound gives about a tenth of it, and the free range never exceeds what Deligne's bound already gives. The
YMClosure lemma worked because β > q + 1 put the shift above the row sum (no gap needed); the Weil shift A sits below 2r.

## Shrunk / skipped / deviations
5003 skipped (Brandt matrices > 3 min). Thresholds from a 92-point scan, not bisection. Cheeger at 389 and 1009 uses sweep cuts
(optimistic; exact enumeration infeasible at H = 33, 84) — it only strengthens the NEG. Random control on fejer and rcos only.
post-hoc: none.
