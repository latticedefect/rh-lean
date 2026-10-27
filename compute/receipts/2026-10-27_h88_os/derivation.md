# h88_os -- derivation (written before computing; 2026-10-27, ~20:10 EDT)

## 1. Conventions (those of `l5core.py` / `pcore.py`)
ĝ(z) = ∫ g(w) e^{iwz} dw. The level's explicit-formula functional W acts on test functions φ of the log variable w;
the engine evaluates, for a list of real functions L_i of support in (−a, a),
  C_ij = W(L_i ∗ L_j) = Σ_{ρ of Λ_S, Re s > 2 − X} (L_i ∗ L_j)^(z_ρ),  z_ρ = −i(ρ − ½)   [zero side]
       = [prime side]  ∫ κ(t) (L_i ∗ L_j)(t) dt,
with κ the distribution
  κ(t) = c·δ(t) − 2 K(|t|)_reg + e^{−|t|/2} − Σ_n c_S(n) n^{−½} δ(t − log n) − [dual remainder at t < 0],
  K(t) = e^{−t/2}/(1 − e^{−t}) = Σ_{k≥0} e^{−(k+½)t}   (arch108: A₀(c108 + 2 tail) + 2∫₀^{2a} (A₀ − A(t)) K(t) dt),
  c = c108 + 2 tail + log(p/108) − log N₁ (+ the regularising ∫K),   e^{−|t|/2} = Γcorr's kernel,
and the dual remainder −I_X[G_D]: G_D(w) = −(log(1 + R_D))′(w) on Re w = X. Expanding G_D = Σ_m b_m e^{−w ℓ_m}
(ℓ_m in the semigroup of log(n/N₁)) and shifting ĝ's contour: ∫ (ĝ_k ĝ_l)(−τ + iY) e^{−iτℓ} e^{−Xℓ} dτ = 2π (g_k ∗ g_l)(−ℓ)
e^{−3ℓ/2} (Y = X − 3/2), so the dual terms sit at t = −ℓ < 0 with weight e^{−3ℓ/2}; where 1 + R_D has zeros w_j with
Re w_j > X the contour integral equals the termwise series minus Σ_j (ĝ_kĝ_l)(z_j) (the far-left zeros of Λ_S, removed).
For even L_i, L_i ∗ L_j is the correlation A_ij(t) = ∫ L_i(w) L_j(w + t) dw and C is the record's Q.

## 2. Weil's form and the reflection
Weil's quadratic form is Q(g) = W(g ∗ g̃), g̃(w) = conj g(−w) (the involution of the convolution algebra; on the
multiplicative side g̃(u) = conj g(1/u)/u). For real g, g̃ = θg with θg(w) := g(−w), and (θg)^(z) = ĝ(−z), so
  B(f, h) := W(f ∗ θh) = Σ_ρ f̂(z_ρ) ĥ(−z_ρ),  Q(g) = B(g, g); for z_ρ real (ρ on the line) the summand is |ĝ(z_ρ)|².
W (s ↔ 2 − s in the record's weight-2 normalisation, centre ½ here) acts on w as θ. B is θ-invariant (B(θf, θh) = B(f, h))
iff κ is even; for Λ_η (self-dual) it is; for the level κ carries S on t > 0 and D on t < 0, so it is not, and only the
symmetric part B_sym of B is seen by the quadratic form Q.

## 3. The OS form
OS reflection positivity of Q with reflection θ: Q^OS(g) := B_sym(θg, g) ≥ 0 for all g with supp g ⊂ (0, a).
B(θg, h) = W(θg ∗ θh) = ∫ κ(−t)(g ∗ h)(t) dt and B(h, θg) = W(h ∗ g) = ∫ κ(t)(g ∗ h)(t) dt, so
  Q^OS(g) = ∫∫ g(x) g(u) κ_e(x + u) dx du,   κ_e = (κ(t) + κ(−t))/2,  x + u ∈ (0, 2a):
**a Hankel form in κ_e on (0, 2a)**, whereas Weil's Q(g) = ∫∫ g(x)g(u) κ(u − x) is a Toeplitz form in κ on (−2a, 2a).
In the engine: on the augmented list [g_0 … g_{M−1}, θg_0 … θg_{M−1}], OS₊ := C[:M, :M] = ∫ κ(t)(g_k ∗ g_l)(t) dt (S side),
OS₋ := C[M:, M:] = ∫ κ(−t)(g_k ∗ g_l) (dual side), Q^OS = (OS₊ + OS₋)/2. Test-function class: smooth real g compactly
supported in (0, a) (no evenness; the bump vanishes to all orders at 0 and a), so θg and g have disjoint supports.

## 4. What each term contributes (exact, termwise)
Write H_c(g) := ∫∫ g(x) g(u) c(x + u). The OS positive cone: H_c ⪰ 0 for all one-sided g on (0, ∞) iff c|(0,∞) is the
Laplace transform of a positive measure, c(t) = ∫ e^{−λt} dμ(λ), μ ≥ 0 on ℝ (Bernstein–Widder for Hankel forms; in OS
language, a reflection-positive translation-invariant two-point function has a positive spectral (transfer-matrix)
representation; this is the classical equivalence, quoted from memory). On a finite interval (0, 2a) the condition is the
finite-interval analogue (Hankel kernels positive on (0, a)); a rank-one crossing kernel c F(θx)F(u), c ≥ 0, is the
lattice form of one exponential.
- local terms (∝ δ(t)): H = ∫ g(x) g(−x) dx = 0 on one-sided supports: **one-sided, contribute 0**.
- archimedean: κ ∋ −2K(t), K = Σ_k e^{−(k+½)t}: H_{−2K} = −2 Σ_k (∫ g e^{−(k+½)x})² ≤ 0: **negative crossing kernel** (a sum of
  rank-one negative crossings; eigenvalues decay fast, numerically low rank). The brief's "unless the archimedean term
  dominates" is upside down: the archimedean term is OS-negative.
- Γcorr: +e^{−t/2}: H = (∫ g e^{−x/2})² ≥ 0: **positive crossing kernel, rank 1**.
- S-comb: −c_S(n) n^{−½} δ(t − log n): H(g) = −c_S(n) n^{−½} ∫ g(x) g(log n − x) dx; the operator g ↦ g(log n − ·) is an
  involution on L²(0, log n), with eigenvalues ±1 on even/odd functions about (log n)/2: **indefinite for either sign of
  c_S(n)** (zero if log n ≥ 2a); not of the form c F(θ·)F(·). Only on OS₊.
- dual remainder: termwise δ's at t = −ℓ_m with weights −b_m e^{−3ℓ/2}: **indefinite** for the same reason; the removed
  far-left zeros w_j contribute (ĝ_kĝ_l)(z_j) with complex z_j: 2 Re e^{−iz(x+u)}-type, rank 2, inertia (1, 1) unless z_j is
  purely imaginary. Only on OS₋.
- zero side, for comparison: each zero on the line, z = γ real, contributes 2 cos γ(x + u) = 2[cos γx cos γu − sin γx sin γu]:
  inertia (1, 0, 1) on any span that separates cos γx and sin γx. A zero would contribute a definite (rank-one positive)
  crossing kernel only if z_ρ were purely imaginary, i.e. ρ real.
- pole/photon (ζ route): kernel e^{t/2} + e^{−t/2} (residues at s = 0, 1): H = (∫ g e^{x/2})² + (∫ g e^{−x/2})² ≥ 0:
  **positive, rank 2**.

Consequence (exact, given §3–4): Weil's form is not reflection-positive in the OS sense with θ = W unless the zero side
is a positive Laplace measure, i.e. all z_ρ purely imaginary (all zeros real); that is false for every L-function here.
So Q^OS must be indefinite as soon as the span resolves a few zeros (and on short spans, where the 1/t singularity of
K dominates, it must be nearly negative definite). For a finite form F_p converging to Q_η on a fixed span V ∪ θV: the RP
cone on V is closed, so if Q_η^OS is indefinite on V, F_p^OS is indefinite on V for all large p; no reflection-positive
"Wilson action" with θ = W can converge to Q_η on that span. This is a theorem-shaped statement (closedness + one computed
negative direction of Q_η^OS), not a numerical observation.

## 5. Euclidean versus Minkowski (my reading, not a citation)
Weil positivity of κ (Toeplitz, Bochner: κ = FT of a positive measure, real frequencies γ) is the Minkowski/Wightman-side
positivity of a two-point function; OS positivity (Hankel, Laplace measure on real exponents) is the Euclidean side.
In OS the two are linked by analytic continuation t ↦ −iτ: a Euclidean two-point function e^{−E|τ|}, E ≥ 0, continues
to e^{−iEt}. Here the Weil distribution's zero side Σ_γ e^{iγt} continued to t = iτ is Σ_γ e^{−γ|τ|}-type, which is a
positive Laplace measure iff all γ are real and positive-paired, i.e. RH: the "Euclidean Weil distribution" would be
reflection-positive exactly under RH. But its prime side requires the continuation of δ(t − log n) to imaginary shift
(a Dirichlet series continued off the real log axis), which is not term by term; so a termwise (constructive, Wilson-like)
OS structure is not available on the real log axis, and the record's Q^(X) lives on the real axis.

## 6. Literature, from memory (not checked here; to be verified before citing)
- Yoshida (1992, "On Hermitian forms attached to zeta functions"): Weil's quadratic form is positive for test functions
  supported in a sufficiently small interval around 0 (multiplicatively [e^{−ε}, e^{ε}] style), since there the prime
  side is absent and the archimedean term is positive in the Toeplitz sense. That is Weil (Toeplitz) positivity, not OS.
- Connes–Consani (2021–23, "Weil positivity and trace formula, the archimedean place" and sequels): the archimedean
  contribution to Weil's form is positive on test functions supported in [λ^{−1}, λ] for λ up to about √2 (precisely: the
  semilocal trace formula; positivity of the archimedean place in that range), extended by the prolate-spheroidal
  analysis; again Toeplitz/Weil positivity on small supports. I recall no result on OS (Hankel) positivity of Weil's
  form, and §4 says why: the archimedean kernel is OS-negative.
- Osterwalder–Seiler (1978): lattice gauge theory with Wilson's action is reflection-positive for reflections through
  lattice planes and through planes between sites, because the action splits as S₊ + θS₊ + Σ c θF·F with c ≥ 0.
  Bernstein–Widder: completely monotone ⇔ Laplace transform of a positive measure; positive Hankel kernels on (0, ∞)
  are exactly those.

## 7. What the computation checks
(a) that Q^OS for Q^(2.5) and for Q_η is indefinite on one-sided spans at a ≤ (log N)/2, and its inertia; (b) the termwise
signs of §4 numerically (archimedean block negative semidefinite, Γcorr rank one positive, comb/dual indefinite, local 0);
(c) the controls; (d) the instrument: the Weil (Toeplitz) block of the same one-sided functions must be positive definite
(positive_chase) and θ-invariant for Q_η.
