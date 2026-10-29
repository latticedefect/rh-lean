# exp_fricke_parity_v2 — proposal (written before any computation; first draft 2026-10-29 14:54 EDT, registered 15:02 EDT)

Tom: "the fricke parity gram might not be done properly with the shift or complex time or the same proof harness".
The question: does the odd (sine) window form have a Gram (or pencil-Gram) realisation by level vectors under three changes,
each alone and combined, at p = 1013, 5003, 20021 (N = 9, 46, 185)? Only cached data are used.

## Objects
- **Targets** (15 × 15, odd span g_k = sin(2πkw/L)β(w), k = 1..15, |w| < L/2, L = log N; L²-orthonormalised with A0):
  T_η = Q_η = arch108 − comb_η from the 2026-10-26 window forms (`fpw_<N>.json`, 40 digits);
  T_X = Q^(X) of the positive_chase harness (`pcore.LevelForms.QX`, float64), on the same sine span at a = L/2, X ∈ {2.5, 3.5, 5}.
- **Level vectors**, in the Hecke eigenbasis of the η row's cyclic space (P_η = Σ c_f φ_f, w_f = |c_f|², photon-free).
  Sources: 1013 and 5003 from the cached Brandt matrices (`exp_hecke_generator/level_<p>.npz`: B_q, u, CM, W); 20021 from
  `weight_aspect/brandt_decomp_20021.npz` (w_f, a_f(q)). H_ℓ = (ℓ+1) − T_ℓ, with ℓ = 2 throughout.
- **Free-coefficient families.** Every vector is a function F(T)P, so Gram_ij = Σ_f μ_f conj F_i(f) F_j(f), where
  μ_f = w_f (Eichler) or μ_f = w_f(4ℓ − a_f(ℓ)²) (pencil).
  - (1a) real time: e^{i t_j H} P, t_j = 0.2 j, j = −40..40.
  - (1b) imaginary time: e^{−β_j H} P, β_j = 0.05 j, j = 0..80.
  - (1c) complex time: e^{i(t_j + iβ)H} P, β = 0.5.
  - (3b) several primes, unrestricted: T(2^a 3^b 5^c 7^d) P with exponents ≤ 3.
  - Combined with the shift: each of these against T_X.
- **Informative variants** (fixed maps, plus the window clause).
  - (F1) v_g = ∫ ĝ(t) e^{itsH} P dt = 2π g(sH) P. Gram = c Σ μ_f g(sλ_f) h(sλ_f); best c ≥ 0, s on a grid.
  - (F2) the heat version v_g = g(s e^{−βH}) P.
  - (F3) the complex-time version v_g = ∫ ĝ(t) e^{i(t + iβ)sH} P dt: the Gram is Σ μ_f e^{−2βsλ_f} g(sλ_f) h(sλ_f) (real λ).
    The fit is over (c, s, β).
  - (F4) several primes, multiplicative: v_g = Σ_n g(log n) n^{−1/2} T(n) P over n = 2^a 3^b 5^c 7^d < N.
  - (3a) the window-limited several-primes orbit with free coefficients: n = 2^a 3^b 5^c 7^d < N, as in the Lean clause ℓ^j < N.
- **Fit.** With free coefficients C (m × 15), the quantity is d = min ‖C*GC − T‖_F / ‖T‖_F. For PSD G the achievable set is
  {PSD of rank ≤ rank G}. So d = (norm of T's negative part plus its eigenvalues beyond rank G) / ‖T‖. Each fit is also
  rebuilt explicitly and checked in float. Reported for each fit: d, the numerical rank of G (relative 1e−12), and the inertia of the fit.
- **Controls.** The same computations with random real symmetric matrices of the same size: a random orthonormal eigenbasis,
  eigenvalues uniform in the Ramanujan band [−2√ℓ, 2√ℓ], commuting across ℓ for (3), and P a random unit vector. Seed 20261029.

## Registered predictions
**Tom's rule.** POS = some variant fits to d < 1e−6 with a realisation of the right signature (PSD for Eichler, Π₁ for
pencil) at all three levels. NEG = d ≥ 0.1, the 2026-10-26 floor, for every variant.

**Mine.**
- **Free-coefficient families.** The 2026-10-26 obstruction was only the rank cap M. A free-coefficient family whose cyclic
  span has ≥ 15 directions fits a positive definite target exactly, by linear algebra. So (1a)–(1c) and (3b) reach the float
  floor at every level where T is PD, and the random controls do the same. That is a POS by Tom's rule which carries no
  Brandt information, and the verdict line will say so.
- **(3a), window-limited orbit.** Rank-capped at 1013: 8 vectors < 15, so d ≈ 0.54, the 2026-10-26 d(8) floor. It fits at 46 and 185.
- **Q^(X) with a negative square on the odd span.** d equals its negative part, for Eichler and pencil alike. P_η is
  photon-free, so its pencil Gram is PSD and Π₁ cannot use its one negative slot.
- **Fixed maps (F1)–(F4).** They do not fit: d ≥ 0.3 at every level, for Brandt and control alike.
- **Informative verdict.** Decided by the fixed maps and (3a): NEG if they all stay at d ≥ 0.1.

## Departures, registered before running
- **Shared checkout.** In the first attempt (14:17) the main checkout was shared with the orchestrator's live session, and a
  worktree is blocked by the hooks. This rerun is in the main checkout on `exp/fricke-parity-v2`, reset to main at 99066a1.
- **Time.** Cap 45 min from 15:01. Shrunk to cached data, ℓ = 2 for the flows, and three X values.
