# exp_hecke_generator: is the window kernel's Krein–Langer generator in the Hecke algebra? (proposal, written before any run)

Date 2026-10-26 (06:58 EDT). Continues LIVE_PROOF §7.10 L7 ("look for a v", stopped before any fit was run) and L8
(`KreinLanger.lean`). Scratch only: everything is written to this folder; nothing under `rh-lean/` or `new-physics/` is modified.

## What was reused from find_v (read in full)

`find_v/` holds only the level-data builder `fv_build.sage` (+ its preparse, logs, JSON receipts; the `.npz` caches live in
`new-physics/openai-math/research/sage_2026-10-24/find_v/`). No fit, no kernel, no generator was ever computed there: the
search was stopped after the build. Reused: its construction of the Fricke involution W (pair classes by the left-order theta
series, raise precision until groups have size <= 2) and its checks (W^2 = 1, u∘W = u, W T_l = T_l W). Its 20021 log shows
`W T_l = T_l W: False` (the left-order pairing is not W there); 5003 passed. 20021 is not used here.
Also reused: the CM-cell construction of `brandt_rows/rows_data.sage` (optimal embeddings of Z[6ω], D = −108), the row
vectors P_r = Σ_k ω^{rk} e_{x_k}, and the conventions of `pontryagin_index` E/F (B(n) = Sage `hecke_matrix(n)` = M(n) diag(u)^{-1},
Eichler product <x, y> = x* diag(u)^{-1} y, P~ = diag(u)P, <P_r~, B(n)P_r~> = G_r(n)); `mp_window.lambdas` (Λ for L(η) and Z₀,
gated against joint_weil there) imported read-only for the explicit-formula gate.
Brandt matrices are recomputed with Sage `BrandtModule(p)` at p = 167, 1013, 5003 (the 5003 cache holds only T2, T3, T5, T7;
T(n) for all n < 46 needs T_q for every prime q < 46). 20021 skipped (W check failed in the cache; T_q for q < 185 at
H = 1669 is outside the budget).

## Definitions

**Coordinates.** U = diag(u). Symmetric (Eichler-orthonormal) coordinates y = U^{-1/2}x; S(n) = U^{-1/2} M(n) U^{-1/2} real
symmetric = the Eichler-self-adjoint T(n). Rows: e_η = U^{1/2}P_η/norm (unit), e_0 likewise for P₀ (trivial row).
Pencil metric at q: G_q = 4q − S(q)^2 (inertia (H−1, 0, 1), pontryagin_index E).
Hecke eigenbasis: orthonormal eigenvectors f_j of a generic real combination of S(q), q <= 47; λ_j(n) = f_j^T S(n) f_j;
Gross weights w_j = |<f_j, e_η>|^2 (Σ w_j = 1).

**Spans.** V_N = span{S(n)e : 1 <= n < N}, N = p // 108 (the window; G_η(n) = 6a_η(n) exactly for n < N);
V_40 = span{S(n)e : n <= 40} (at 167, where N = 1, and as a second span at 1013);
Z = the cyclic (Hecke-invariant) span of e = span{π_j e : w_j > 1e-14}, dim J. On Z, by multiplicity one, the Hecke algebra
is exactly the algebra of operators diagonal in {f_j} (maximal abelian, its own commutant). On V_N the Hecke operators act
only as compressions T_c(n) = Q* S(n) Q (Q orthonormal basis of V_N), which need not commute: V_N is not Hecke-invariant.

**Window kernel (target).** For L(η) (conductor 108, Γ_C(s), self-dual, no pole), regularised by the Gaussian test function
ρ^(γ)^2 = exp(−ε^2 γ^2), ε = 0.2 fixed at all levels:
  K_η(t) = Σ_γ exp(−ε^2γ^2) e^{iγt} = arch_ε(t) − comb_ε(t),
  arch_ε(t) = (1/2π)∫ exp(−ε^2 r^2) cos(rt) [log(108/4π^2) + 2 Re ψ(1/2 + ir)] dr,
  comb_ε(t) = Σ_n Λ_η(n) n^{-1/2} [g_t(log n) + g_t(−log n)],  g_t(x) = (2ε√π)^{-1} exp(−(x−t)^2/4ε^2).
Both sides are computed (zeros from PARI `lfunzeros` of ζ_{Q(∛2)}/ζ to height 60; Λ_η from mp_window) and must agree
(gate: max difference <= 1e-6 relative to K(0)). Normalised K := K_η/K_η(0). For Z₀ (trivial row, ζ_K·P·R, k_108, Λ_{Z₀}):
  K_{Z₀}(t) = Σ_γ exp(−ε^2γ^2) e^{iγt} − 2 exp(ε^2/4) cosh(t/2) = arch_ε − comb_ε (pole removed; zeros of ζ, L(χ₋₃),
  2^s + 2^{1−s}, 3^s − 1 + 3^{1−s}).
Window: lags t = x_i − x_j, x_i on a uniform grid of 41 points in [−L/2, L/2], L = log N (5003: 3.829; 1013: 2.197); at 167,
L = log 41 (no window identity there: N = 1). Misfit of a coefficient f against K:
  d(f) = (Σ_{i,j}|f(x_i − x_j) − K(x_i − x_j)|^2 / Σ_{i,j}|K(x_i − x_j)|^2)^{1/2}.
(The brief's "|t| < (log N)/2" is the support of the test functions; the kernel matrix then needs lags |t| < log N.)

**(A)** f_l(t) = <e_η, exp(itc·ham_l) e_η>, ham_l = (l+1) − T(l), l = 2, 3, 5; best complex scalar and best time scale c > 0
(grid + refine), raw and with the mean frequency removed (the (l+1) phase is a pure shift); also on lags |t| < L/2.
H_c = Σ c_l log l · ham_l with c fitted (Nelder–Mead, many starts). Expected (H-283): Plancherel/Kesten–McKay-shaped, d ≈ 0.5–1.

**(B) the fit.** On V (= V_N, V_40, Z), dim m, e₀ = e_η: A = U diag(α) U* with U* e₀ = c (|c_a|^2 = spectral masses).
Krein–Langer initialisation: atoms ±γ_k (zeros of L(η)), masses ∝ exp(−ε^2γ_k^2), the m lowest |γ| kept if 2·#zeros > m;
refined by L-BFGS on (α, masses) against K. The fit depends only on the spectral measure of A at e₀; U is completed by a
Householder map e_1 -> c times a Haar-random unitary on the complement (seeded): that is the gauge.
 (i) r_n = ||[A, T(n)|_V]||_F / (||Ã||_F ||T̃(n)|_V||_F) (tilde = trace removed), n = 2, 3, 5, 7; distance of A to the full
     commutant of {T(n)|_V : n = 2, 3, 5, 7} (null space of X -> ([X, T(n)])_n, Frobenius projection), relative to ||Ã||.
 (ii) residual ρ = ||Ã − proj Ã||_F/||Ã||_F of the projection onto span{I, T(n)|_V : n < N} (n <= 40 at 167; Frobenius in
     Eichler-orthonormal coordinates = Eichler-weighted Hilbert–Schmidt). On Z also onto the full Hecke algebra (the diagonal
     in {f_j}).
 (iii) gauge-honest: minimise (i) (sum over n = 2, 3, 5, 7) and (ii) over V in U(m) with V e₀ = e₀ (Riemannian gradient
     descent on the stabiliser, V <- V·exp(Ω), Ω skew-Hermitian with Ω e₀ = 0, Armijo steps, restarts); and, on Z, the exact
     gauge-and-extension-free criterion: A is gauge-equivalent to a Hecke element iff its spectral measure at e₀ is
     Σ_j w_j δ_{α_j} for some real α_j. So the decisive number is
       d_Gross = min_α d(Σ_j w_j e^{iα_j t})  (Gross masses fixed, positions free: every such A IS in the Hecke algebra),
     against d_free (unconstrained) and against the same fit with random masses (Porter–Thomas weights of a random unit
     vector in C^J, 5 seeds). Window-Hecke version: α_j = Σ_{n<N} c_n λ_j(n) (A in span{T(n) : n < N} on Z), d_win = min_c d,
     against fake eigenvalues (Sato–Tate i.i.d. angles per prime, Hecke-multiplicative; 5 seeds).
 Controls beside every measurement: A_rand = random Hermitian with A_fit's spectrum (Haar eigenvectors); ham_2|_V
 (compressed on V_N; exact on Z, where it must give 0); the thesis's H = 3I − B2 at 167 (= ham_2 in Eichler coordinates);
 positive control for the optimiser: V0·ham_2|_V·V0* with V0 random in the stabiliser (gauge minimisation must return ≈ 0
 for (ii)); a fake-target A fitted to a random measure of K's scale, for (iii).

**(C) Π₁.** e₀ = e_0 (trivial row), pencil metric G_q (q = 2, 3) restricted to V; target K_{Z₀}. A pencil-self-adjoint
(A = G^{-1}S, S Hermitian). Krein–Langer Π₁ initialisation: positive atoms at the zeros, the pole as a neutral pair (x, y),
[x, y] = 1, eigenvalues ±i/2, coefficient −2exp(ε^2/4)cosh(t/2), mapped onto V by a pencil-unitary (Witt) map fixing e₀.
Same commutant tests. Membership criterion on Z(e_0): a pencil-self-adjoint Hecke element is diagonal with real entries, so
its ghost is the photon as a real negative atom of fixed pencil mass w_ph(4q − (q+1)^2), never a non-real pair;
d_Gross^Π₁ = min over real positions with those masses, against the ghost-pair fit.

**(D)** W = T_p on V (exact on Z, compressed on V_N): ||[A_fit, W]||, ||{A_fit, W}|| relative to ||A_fit||, W-parity block
fractions of A_fit (even–even, odd–odd, cross), with the random control.

**(E)** m_k = <e₀, A^k e₀> for A_fit, for the first 40 zeros of L(η) (Gaussian weights; unit weights), for the Hecke spectral
measure of T(2) at e_η (Gross weights at λ_j(2)) and for the d_Gross measure. Toeplitz (ASW/Edrei) minors of
a_k = m_{2k}/(2k)!, orders 2–6, consecutive + 1500 random per order, normalised as total_positivity's `norm_minor`, mpmath
50 digits. Σ a_k w^k = ∫cosh(γ√w)dμ, so this tests real-rootedness in x of K(x) = ∫cos(γx)dμ: the Fourier dual of
total_positivity's test (real-rootedness of Λ_η); the comparison is structural.

**(F)** det(1 − uA_fit) on V; Π_j(1 − λ_j(2)u + 2u^2) on Z and det(1 − uT_c(2) + 2u^2) on V_N; Π_{k<=40}(1 − u^2γ_k^2) (the
truncated Hadamard product of Λ_η(1/2 + i/u)); compared on u in [−0.3, 0.3] (relative L2 of the normalised functions) and by
zero geometry (real u = 1/α vs the circle |u| = q^{-1/2}).

## Hypothesis and what refutes it

H: "the generator demanded by the window kernel lies in the Hecke algebra on the orbit span."
Expected under H: (iii) gauge-minimised commutator and projection residual at the positive-control (optimiser-floor) level,
decreasing with N (167 -> 1013 -> 5003); d_Gross at the d_free level and clearly below the random-mass control; d_win small and
clearly below the fake-eigenvalue control.
Refutes H: gauge-minimised residuals at the random-control level (≈ 1 for (ii)), not improving with N; d_win at the
fake-eigenvalue level. Restatement (no content either way): d_Gross equally small for random masses (a large maximal abelian
algebra realises any window measure; membership then says nothing about Hecke structure).
Precision: Brandt matrices exact (Sage, integer); zeros PARI (38 digits); fits and commutators float64 (numpy/scipy); moments
and minors mpmath 50 digits. Budget ≈ 2 h; levels dropped rather than overrun, and said so.
