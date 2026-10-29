# flow_entropy — proposal (written before any computation of this experiment; 2026-10-29, written 09:29 EDT)

Tom's idea: "the zeros get squeezed at the limit and vanish/show up — it's Ricci flow on the spectral graph", plus "cone
rigidity theory". Three registered parts (A) preserved cone / maximum principle, (B) monotone entropy with square derivative,
(C) cone rigidity (equality case). Engine: `compute/sage/positive_chase/pcore.py` (imported unchanged, with
`compute/sage/link5/l5core.py`). Python: `sage -python` (Sage 10.9, as the positive_chase RUN.md).

## 0. Objects
- Q^(X) = arch_p − comb_S − log N1·A0 − I_X[G_D] (pcore `LevelForms.QX`), spans cos16 / thesis6 of l5core, eigenvalues
  generalised against A0 (`gen_eig`). Q_η = arch108 − 2comb_η (`LevelForms.Qeta`).
- **Analytic fact registered before computing (it decides the shape of the answer).** By the contour shift that defines
  Q^(X) (positive_chase Lean candidate (a)), Q^(X) = Σ over the zeros of Λ_S with Re s > 2 − X of the zero term, all heights.
  Hence at a fixed level **Q^(X) is a step function of X**: constant between the abscissae Re w = 2 − Re ρ of the zeros, with a
  jump at each, equal to the zero's term 2Re(u uᵀ), u = ĝ(−i(ρ − ½)) (l5core `zero_form`). For an off-line zero u = a + ib with
  b ≠ 0 and 2Re(u uᵀ) = 2(aaᵀ − bbᵀ) has signature (1,1) whenever a, b are independent. So I predict: dQ/dX = 0 to numerical
  noise on open X-intervals, and a sum of point masses of signature ≤ (1,1) each at the band / far-left zeros.
- **Correction to the brief's premise (registered, from positive_chase's RESULTS, not new):** Q^(X) converges to Q_η as
  **p → ∞ at fixed X** (5.1 → 1.1 → 0.6 %), not as X → ∞ at a fixed level. As X → ∞ at a fixed level, Q^(X) → Q_level (every
  zero of Λ_S), which is indefinite (5003: −55.1 cosine L/2 at X = 4, −2155 at X = 5). The "X = ∞ limit" row in the tables is
  therefore Q_level-like; Q_η is reported as the separate cone point (the p → ∞ limit), as the brief's (B4) and (C) ask.
- Flow direction: t = −X (X decreasing from 8 to 2.5) is the "flow": it removes zeros left of Re s = 2 − X, and it is the
  direction in which the level's form is known (positive_chase) to end positive definite at X = 2.5. Both directions reported.

## Grid, levels, spans (registered)
- X ∈ {2.5, 2.625, …, 8.0} (45 points) at 5003 (cached rows `rows_5003.npz`, NMAX 7560, read in place; **the extended 5003
  rows of link5 are not on this machine**, so the cached rows are used; at X = 2.5 they give λ_min 3.1641e−4 cosine L/2 against
  positive_chase's 3.1639e−4 on 410000 rows — this one number was read in a 20-second engine probe before this file, the only
  computation before it). Half-row check at every grid point (row cut at half its length) sets the tolerance.
- dQ/dX by central differences, h = 0.02 and h = 0.05 at every grid point (step-size stability = the two agree).
- Jumps ΔQ_k = Q^(X_{k+1}) − Q^(X_k) between consecutive grid points (the object the step-function fact says carries everything).
- 20021 (cached rows, NMAX 34275): X ∈ {2.5, 2.75, …, 8} (23 points), FD h = 0.05 only. 50021 (cached rows, NMAX 214419):
  X ∈ {2.5, 3, 3.5, 4, 5, 6, 8}, FD h = 0.05, support (log 46)/2 only. Shrunk if a level would take > 5 min.
- Supports a = (log 46)/2 and (log 46)/4 (the fixed spans; = 5003's own L/2, L/4). Spans cos and thesis.

## (A) Preserved cone / maximum principle
At each X: λ_min(X), bottom generalised eigenvector v(X) (A0-normalised), d(X) = v·(dQ/dX)·v (both h), and across each step
j(X_k) = v(X_k)·ΔQ_k·v(X_k). "Small": λ_min ≤ 10·λ_min(Q_η) on that span (negative included).
- POS: in the flow direction (X decreasing) every step taken while λ_min is small has v·ΔQ_{-}·v ≥ −tol (pushes into the cone)
  and the cone, once entered, is never left, at every level / support / span; and the same failure does NOT occur for (ii).
- NEG: a resolved step in the flow direction that exits the cone, or a resolved push out of the cone at small λ_min; or the
  derivative is zero a.e. so the condition is vacuous (then the "maximum principle" is a statement about jumps only, and I
  report the jumps' sign). Threshold for "resolved": |value| > 10 × (FD h-disagreement + half-row change + 1e−13·‖Q‖).
- My prediction: d(X) is noise (vacuous) on open intervals; in the +X direction the cone is left at 5003 (X ≈ 3.7, the
  band zero −1.72 + 39.07i) — so the cone is not preserved under +X; under −X it is entered and then (on this grid) not left:
  POS-looking, but by the step-function fact only because no zero is crossed below X ≈ 3, i.e. not a maximum principle.

## (B) Entropies (registered before computing; λ_i generalised eigenvalues of Q^(X) on the span, ascending; n = span dim)
- (B1) F1 = log det(A0⁻¹Q) = Σ log λ_i (defined when PD; else report Σ log|λ_i| and the count of negatives).
- (B2) F2 = Σ_i w_i log λ_i with w_i = λ_i(Q_η)⁻¹ / Σ_j λ_j(Q_η)⁻¹ (rank-matched; weights stress the soft directions of the limit).
- (B3) F3 = −log λ_min.
- (B4) F4 = D(Q‖Q_η) = tr M − log det M − n, M = Q_η^{−1/2} Q Q_η^{−1/2} (Stein loss / Bregman divergence of −log det; ≥ 0,
  = 0 iff Q = Q_η on the span; defined when M is PD).
- For each: monotone along the X grid (sign of every resolved step); derivative a sum of squares: dQ/dX (FD) and ΔQ_k checked
  for PSD / NSD — **report the inertia (n+, n0, n−) of dQ/dX and of each ΔQ_k at every X** (tolerance as above).
- POS: some F_i is monotone in X on every level/support/span AND the corresponding dQ/dX (or every ΔQ_k) is semidefinite of one
  sign (a Gram matrix, "derivative = sum of squares"), and (ii) breaks it. NEG: no F_i monotone with a semidefinite derivative.
- Prediction: dQ/dX inertia (0, n, 0) (all unresolved) on open intervals; ΔQ_k at a band-zero crossing of signature (1,1)
  (indefinite) ⇒ no entropy has a square derivative ⇒ NEG for B1–B4; F_i may be monotone between crossings only trivially (constant).

## (C) Cone rigidity
Statement registered: if the monotone functional F from (B) is constant on an X-interval, then Q^(X) = Q_η on the span.
Test: per X, deficit δF(X) = F(X) − F(Q_η) (for F4 that is D(Q^(X)‖Q_η) itself) against dist(X) = ‖Q^(X) − Q_η‖ in the Q_η
metric (operator norm of M − I) and relative Frobenius ‖Q − Q_η‖_F/‖Q_η‖_F; report the ratio range δF / dist² (F4 is
quadratic near M = I) across X, supports, levels. And: is X ↦ D(Q^(X)‖Q_η) monotone?
- POS: the ratio stays within a factor 10 band across X and levels AND constancy of F occurs only where Q^(X) ≈ Q_η (dist < 1e−3).
- NEG: F constant on an interval where dist is O(10⁻²) or more (the rigidity statement false as stated), or ratio unbounded.
- Prediction: NEG as stated — Q^(X) is constant on intervals (so is every F) while dist(Q^(5003,X), Q_η) ≈ 5 %; Q^(X) → Q_η
  happens in p, not in X. D(Q^(X)‖Q_η) is then a step function in X, undefined once Q^(X) leaves the cone.

## Controls (registered)
- (i) Shuffled-sign dual row: D'(n) = ε_n D(n), ε_n = ±1 i.i.d. (numpy seed 20261029), D'(N1) = D(N1) kept, fed to the same
  Q^(X) at 5003, support (log 46)/2, the 45-point grid, FD h = 0.05. The existing positive_chase controls (pE_controls: the
  Davenport–Heilbronn zero-side form, and the E2 displaced-zero sensitivity) are zero-side forms with no X; there is no
  existing reflection-indefinite flow control, so the closest is a new non-golden (sign-shuffled) dual row. Said so.
- (ii) Fake zero: Q_fake(X) = Q^(X) + zero_form(sp, [(½ + y, γ_f, 1), (½ − y, γ_f, 1)]) (one off-line pair, l5core's
  `zero_form`, which adds the conjugates), γ_f = 10.0, y = the smallest of {0.05, 0.1, 0.2, 0.3, 0.5} that makes
  Q_η + pair indefinite on cos (log 46)/2 (if none, y = 0.5 and the pair is reported invisible). Applied at every X at 5003.
  Prediction: the pair is X-independent, so every derivative / jump diagnostic (A's v·Q'v, B's dQ/dX, ΔQ) is identical for
  real and fake: **the flow diagnostics cannot separate it** (worthless as detectors of an in-strip off-line zero); only the
  static λ_min / F at fixed X can. Also a flow-visible positive control (ii'): a fake far-left zero s_f = −1.0 + 15i switched
  on for X > 3.0 (as the band zeros do), which the jump diagnostics must see.

## Method
Scripts in `compute/sage/flow_entropy/`, outputs in this folder; matrices in `data/*.npz` (gitignored, sha256 in RUN.md),
summaries in json / tables.md. Multiprocessing pool (≤ 8 workers, nice 10). Time cap 30 min wall clock. Post-hoc = labelled.
