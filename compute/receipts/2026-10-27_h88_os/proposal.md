# h88_os -- proposal (written before any computation; 2026-10-27, ~20:05 EDT)

Brief (orchestrator, from Tom's "any connection to babalans work on QCD yangmills" and hint H88, LIVE_PROOF §0.4 item 13):
test (a) of H88 applied to the truncated form Q^(X) of §0.4 item 14 (positive_chase): is Q^(X) reflection-positive
(Osterwalder–Seiler) with W, the functional-equation involution, acting on the log variable as w ↦ −w, and if so by
construction (termwise) or only numerically?

## 0. The question in my words
Q^(X) (X = 2.5) is the level's explicit-formula form with every zero of Λ_S left of Re s = 2 − X removed, computed from the
prime side (comb_S, arch, conductor, the Fricke-dual row through the contour integral I_X). On even window spans of support
|w| < a ≤ (log N)/2 it is positive definite at 20 levels (positive_chase). That is Weil-type positivity: Q(g, g) ≥ 0 for g
on both sides of 0. Reflection positivity is a different condition on the same bilinear form: Q(θg, g) ≥ 0 for every g
supported on one side, w ∈ (0, a), where θg(w) = g(−w). If B(f, h) = ∫∫ f(w) h(w') κ(w' − w) is the bilinear form with
kernel (distribution) κ, then Q(θg, g) = ∫∫ g(x) g(u) κ(x + u) dx du: a Hankel form in κ restricted to (0, 2a), where Weil
positivity is a Toeplitz form in κ on (−2a, 2a). The question is whether the Hankel form is positive semidefinite on
one-sided spans, at the levels and supports where the Toeplitz form is known (numerically) positive.

## 1. Objects (normalisation exactly as `l5core.py` / `pcore.py`)
- One-sided spans on (0, a): `oscos` = b(w)·cos(π k w / a), k = 0 … 15; `osmix` = b(w)·{1, e^{w/2}, e^{−w/2}, w − a/2,
  Gaussian centred a/2 of width a/4, of width a/8}; b(w) = S(w/δ)·S((a − w)/δ), δ = min(a/4, 1/4), S the l5core smooth step.
- The engine computes, for a list of functions L_i, C_ij := W(L_i ∗ L_j) (convolution) for the level's explicit-formula
  functional W (= the even-span Q on even functions). On the augmented list [g_0 … g_{M−1}, θg_0 … θg_{M−1}]:
  Weil's bilinear form B(f, h) = W(f ∗ h̃), h̃ = θh for real h, so B(L_i, L_j) = C_{i, θ(j)}.
  **Q^OS(g) := Q(θg, g)** with Q the quadratic (symmetric) form: matrix (B(θg_k, g_l) + B(g_l, θg_k))/2 = (C[M+k, M+l] + C[k, l])/2.
  Reported also: the two halves OS₊ = C[:M, :M] = W(g_k ∗ g_l) (κ on (0, 2a): the S side) and OS₋ = C[M:, M:] (κ on (−2a, 0):
  the dual side), which coincide for a W-invariant form (Q_η) and differ for the level (S ≠ D).
- Check that the instrument is the right one: the Weil block B(g_k, g_l) on the one-sided functions must reproduce
  positive_chase's positivity (it is the Weil form of functions of support length a, i.e. translation-equivalent to centred
  support a/2), and B(θf, θh) = B(f, h) must hold for Q_η.
- Inertia: generalised eigenvalues against the one-sided L² Gram matrix; resolved as in pG_sweep (tolerance the larger of
  10 × the half-row change, 10 × the I_X float floor, 1e−13 × max|λ|).

## 2. Registered predictions and refutation lines

### (i) The OS form at 5003, 20021, 50021 and three class levels (1013, 1091, 1571 as time allows)
Supports a ∈ {(log 46)/8, (log 46)/4, (log 46)/2} and the level's own (log N)/2 (class levels: own (log N)/2, (log N)/4).
- **Prediction (mine): Q^OS is indefinite on every span at every level and support, with a majority of negative squares at
  short supports and both n₊ ≥ 2 and n₋ ≥ 2 on oscos at a ≥ (log 46)/4.** Reason (registered, derived in derivation.md
  before computing): a Hankel form ∫∫ g(x)g(u)κ(x + u) is PSD on all one-sided g iff κ|(0,∞) is the Laplace transform of a
  positive measure on real exponents (Bernstein–Widder / OS); on the zero side each zero on the line contributes
  2 cos γ(x + u), which has inertia (1, 0, 1); on the prime side each Λ(n) n^{−1/2} δ(t − log n) is a flip u ↦ log n − x,
  inertia (half, ·, half) whatever its sign; the archimedean kernel −K(t), K(t) = e^{−t/2}/(1 − e^{−t}) = Σ_k e^{−(k+½)t}
  completely monotone, is minus a PSD Hankel form, and it dominates for small x + u (K ~ 1/t).
- Refutation: Q^OS PSD (no resolved negative eigenvalue) on any one-sided span at a ≤ (log N)/2 at any level.
- If refuted (Q^OS PSD somewhere): then decide (ii) whether it is termwise.

### (ii) Termwise decomposition of Q^(X)(θg, g)
Terms: the conductor/local terms (log(p/108), log N₁, the constant of arch, all ∝ A₀ = δ(t)); the archimedean kernel
−2K(|t|); the Γ-shift Γcorr (kernel +e^{−|t|/2}); the S-comb −Σ c_S(n) n^{−1/2} δ(t − log n) (t > 0); the dual remainder
−I_X (the D frequencies at t = −log(n/N₁), weight e^{−3/2·log(n/N₁)}, minus the zeros of 1 + R_D right of X); on the ζ
route the pole/photon term (kernel e^{|t|/2}-type).
- **Registered expectation (mine), to be checked numerically term by term:** local terms: exactly 0 on one-sided supports
  (one-sided); archimedean: a NEGATIVE crossing kernel (−Σ_k e^{−(k+½)x} e^{−(k+½)u}, numerically negative semidefinite of
  low numerical rank); Γcorr: a POSITIVE crossing kernel of rank 1 (e^{−x/2} e^{−u/2}); each S-comb term and the dual
  remainder: INDEFINITE (neither c·F(θ·)F(·) with c ≥ 0 nor ≤ 0), on OS₊ resp. OS₋ only; pole/photon: positive, rank ≤ 2.
- The brief's registered expectation, "the prime terms enter Weil's form with a negative sign, so termwise OS positivity
  fails unless the archimedean term dominates": I register the correction before computing: the sign of a prime term does
  not matter for OS (a δ at t > 0 is indefinite either way), and the archimedean term is itself OS-negative, so "the
  archimedean term dominates" makes OS positivity worse, not better. Refutation of my expectation: the archimedean OS block
  has a resolved positive eigenvalue, or a single comb term has a definite OS block (with ≥ 2 functions seeing it).

### (iii) Controls (the instrument separates)
- Positive controls (known RP): the massive free-field kernel e^{−m|t|} (m = ½: Γcorr's kernel alone; and m = 1) and the
  flipped archimedean kernel +K: OS block PSD to the float floor.
- Negative controls: (a) the Gaussian kernel e^{−t²/2σ²} (σ = a/2): Bochner-positive (its Toeplitz/Weil-type block is PSD),
  not RP (its Hankel block indefinite): shows PD ≠ RP on these spans; (b) a single shift δ(t − c), c = a: indefinite with
  inertia ≈ (half, half); (c) the level's own Q_level is not used (its far-left zero weights make the OS₋ block numerically
  meaningless at a = L/2; positive_chase); instead Q_η itself (the limit object) is tested, which is the decisive control
  for H88: RP is closed under limits of forms on fixed spans, so if Q_η^OS is indefinite on some one-sided span, no sequence
  of RP forms (Wilson action or otherwise) can converge to Q_η there.
- Refutation of the instrument: a positive control with a resolved negative eigenvalue, or the Gaussian Hankel block PSD.

### (iv) Ζ route (if time): the photon levels Ξ_p (front_law) at 5003 / 20021 / 50021, same OS test; prediction: indefinite,
  with the photon (pole) term contributing a positive rank-≤2 piece that does not rescue it.

## 3. What would change the record
- Q^OS PSD by construction (each term a nonnegative crossing kernel): a "Wilson action" exists in the literal OS sense; H88
  gets a Lean candidate (the termwise identity).
- Q^OS PSD numerically only: H88 half-open (RP observed, no construction).
- Q^OS indefinite and Q_η^OS indefinite (my prediction): H88's test (a) is NEG in the literal OS sense for Weil's form with
  W as θ, for a structural reason (Hankel vs Toeplitz; Weil positivity is the Bochner/"Wightman" side, OS is the
  Euclidean side, and the explicit formula's prime side is not Euclidean-continuable term by term), and no RP finite form
  can converge to Q_η on spans where Q_η^OS is indefinite.

---
## Addendum (iv), registered 2026-10-27 20:39 EDT (file time of the append) before computing it (coordinator, Tom: "shoot the j"; and (iv)(d), Tom: "the indefinite non golden have the mass gap")

**(iv) Sum of squares in the joint Hecke eigenbasis.** Orchestrator's hypothesis: Q^OS(g) = Σ_f w_f |A_f(g)|² with
w_f = |⟨f, P_η⟩|² ≥ 0 (Gross–Waldspurger), so reflection-positive by construction.
- **My registered reading before computing: FAIL, for three reasons I can state now.**
  (0) Part (i) has already measured Q^(2.5)_OS indefinite at 5003 on every span. A Σ_f w_f |A_f|² with w_f ≥ 0 is PSD, so
  no such representation exists for any functionals A_f.
  (1) The natural per-eigenform piece is the Weil form of L(f, s): Q_f = arch_f − Σ_n Λ_f(n) n^{−½}(δ(t − log n) +
  δ(t + log n)), with Λ_f(q^k) = (α^k + β^k) log q from a_f(q) = λ_f(q)/√q. Its OS block is the archimedean part (kernel
  Σ_{k≥1} e^{−kt}, negative semidefinite) plus involutions J_n (indefinite). So **every Q_f^OS is indefinite** as soon as
  2a exceeds log q for the first q with a_f(q) ≠ 0 (q = 2 for generic f: a > 0.35), and is negative semidefinite below.
  It is never PSD. The W eigenvalue ε_f does not enter Weil's form of L(f) (the root number appears in the functional
  equation, not the explicit formula), so W cannot turn a piece into a square; the conjugation W·P_η = ζ₃P̄_η acts on
  the vector, not on the per-f form.
  (2) Σ_f w_f Q_f^OS ≠ Q^OS (check (b) fails). The explicit formula is linear in −L′/L, and Λ_S = Σ_f w_f Λ_f is a sum,
  not a product. The prime terms agree to first order (c_S(q)/S(1) is the w-average of λ_f(q)·(normalisation)); the
  composite-n terms c_S(n) ≠ 0 (n = q₁q₂, …) and the dual remainder (the far-left and band zeros of Λ_S, which no L(f) has)
  have no counterpart in Σ_f w_f Q_f.
- Measured at 5003 (20021 if time; there is no cached Hecke data at 20021 in the scratchpad: if absent, not done):
  (a) inertia of each Q_f^OS on oscos / ossites at a = (log 46)/8, /4, /2; (b) ‖Σ_f w_f Q_f^OS / Σ w_f − Q^OS‖ against
  ‖Q^OS‖, split into the prime-power part and the rest; (c) the indefinite f by W sector (ε_f = ±1).
- PASS / FAIL as the coordinator wrote: PASS iff every per-eigenform piece is PSD. My reading: FAIL.
- Photon row P₀ (W·P₀ = P₀), if time: same pieces; Σ_f w_f^0 Q_f^OS minus the pole. Prediction: the pole term is a
  positive OS square, not a negative one (RESULTS (iv)), so "Σ w|A|² − |pole|²" has the wrong sign structure for OS.

**(iv)(d) Mass gap.** ham_ℓ = (ℓ+1) − T_ℓ, cusp spectrum h_f ∈ [(√ℓ − 1)², (√ℓ + 1)²] (sealed
RH.KreinLanger.ham_cusp_bounds).
- How the gap enters (derived before computing): the ℓ-term of Q_f^OS is −a_f(ℓ) log ℓ/√ℓ · J_ℓ with
  a_f(ℓ) = λ_f(ℓ)/√ℓ = ((ℓ + 1) − h_f)/√ℓ. So the gap appears as h_f · (log ℓ/ℓ) · J_ℓ, a positive multiple of an
  involution, which is itself indefinite (±1 eigenvalues). The gap-weighted "mass" has a negative part equal to its
  positive part. The gap can shift the coefficient of J_ℓ, but a nonzero multiple of an involution cannot be dominated
  that way.
- Registered reading: **FAIL**. The negative part of an indefinite piece equals its positive part term by term, so no gap
  term absorbs it. Test: for each indefinite f at 5003, the negative mass n_f = Σ(negative eigenvalues of Q_f^OS)
  against the gap term G_f := Σ_{ℓ < e^{2a}} h_f(ℓ) (log ℓ/ℓ) times the involution's norm (= 1), and whether
  n_f/G_f decreases with support. PASS iff every indefinite piece has |λ_min(Q_f^OS)| ≤ the gap-weighted positive bound
  at every span.
- "Golden": at 167, N = 1 and the window is trivial (positive_chase: no window), so Q^(X) is not computable there. At 5003
  the eigenforms are classified by W sector and Hecke-orbit degree (exact T₂ factors 1 (Eis), 3 (cubic), 194, 220 from
  the gross_waldspurger receipt). Whether the degree-194 / 220 fields contain ℚ(√5) is not decided here.
