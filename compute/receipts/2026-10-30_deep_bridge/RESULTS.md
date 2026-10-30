VERDICT: NEG — the finite Brandt levels carry Deep-RH-type convergence, but it does not transfer. On the graph side, the cusp Euler product at ℓ converges on its critical circle at every level, with error ≈ C_p/M and C_p ≈ (0.7–1.2)·H. That is automatic: random spectra with the same shape converge just as well, and it is not uniform in the level (the M needed for error 0.01 grows like H). The bridge objects (the η-row and photon-row Euler-product proxies) equal L(η) and the window series only on the coefficient window n < N₀. They deviate from the first coefficient after it (X_tol/N₀ = 1.00 at 5003, 20021, 50021), and the error on scaled windows x ≤ 10N₀ does not decrease with p. ζ's own plain Euler product diverges at ε = 0, 0.01 and 0.05; only the pole-normalised product converges, slowly, like (log x)^{−1.1}. Corollary: the hypotheses of the sealed Euler-product doors (closing_shot §4, §5) are unconditionally false.

Proposal: `proposal.md` (written 18:00–18:09 EDT, commit 0761c66, timestamp fix d8ad424, before any computation). Numbers: `tables.md` (T1–T5),
`data/summary.json`, `data/zeta_A.json`, `data/graph_B1.json`, `data/rows_B2.json`, `data/rows_B2_posthoc.json` (post hoc), logs.

## (N) Normalisation: PASS
We compared the Λ-cut sum minus log ζ(s) minus li(x^{1−s}) (li(x^{1−s}) := −E₁((s−1)log x)) with Σ_{|γ|≤1000} E₁((s−ρ)log x). The zeros are 649 PARI ordinates, both signs. At s = ¾ + 17i the difference is 5.1e−4, 4.9e−5 and 1.5e−4 at x = 10^4, 10^5 and 10^6. The registered bar was ≤ 0.05. At ½ + 17i it is 5.1e−3, 8.7e−4 and 4.9e−3 (reported only). So the pole term li(x^{1−s}) and the sign of the zero sum are right.

## (A) ζ, ζ_K, L(η) on σ = ½ + ε, x ≤ 10^8 (5 761 455 primes), 8 heights t ∈ [10, 1000]
- **(D1) The plain partial Euler product diverges at every ε tested, as registered.** At 10^8, max_t |log|P_x/ζ(s)|| is 48.4, 40.3 and 19.3 for ε = 0, 0.01 and 0.05. That is |P_x/ζ| up to e^{48}, and it is the pole term: |li(x^{1−s})| = 54.2, 45.1 and 21.6 at t = 10. The same holds for ζ_K (48.4 / 40.3 / 19.3). L(η) has no pole and shows no such growth (0.5 / 0.4 / 0.2). The brief's "for ε > 0 convergence to ζ(s) should already be visible" is false for the plain product. It is true only after the pole is divided out.
- **(D2) Pole-normalised error E = log P_x − log ζ − li(x^{1−s}), median over t from 10^3 to 10^8:**

  | L | ε = 0 | ε = 0.01 | ε = 0.05 | κ (|E| vs log x), ε = 0 / 0.01 / 0.05 |
  |---|---|---|---|---|
  | ζ | 0.146 → 0.068 | 0.136 → 0.056 | 0.102 → 0.027 | −1.11 / −1.22 / −1.68 |
  | ζ_K | 0.207 → 0.089 | 0.195 → 0.074 | 0.152 → 0.035 | −1.10 / −1.21 / −1.67 |
  | L(η) | 0.873 → 0.443 | 0.807 → 0.360 | 0.569 → 0.142 | −0.73 / −0.87 / −1.43 |

  - The maximum over t at 10^8 is 0.305 (ζ), 0.464 (ζ_K) and 0.533 (L(η)).
  - Registered predictions: |E| at 10^7 in [0.02, 0.5] held (ζ, all t). κ in [−1.5, −0.5] held at ε = 0 and 0.01 for all three. ε = 0.01 is indistinguishable from ε = 0, as registered. ε = 0.05 gives κ ≈ −1.7, the x^{−ε} factor on top of 1/log x.
  - The decay is not monotone: the median at 10^8 is larger than at 10^6. On these ranges Deep RH is visible only as a slow ~1/log x decay with O(1) fluctuation, as registered.
- **Controls (T3).** We measured the increment of the normalised log over a decade (median over t):
  - At ε = 0: ζ 0.078 (10^5→10^6) and 0.051 (10^6→10^7). Cramér random primes 0.358 and 0.358. Steinhaus random phases 0.401 and 0.285.
  - The random objects do not settle (variance Σ1/p diverges); the arithmetic one shrinks. This is the registered separation, and the registered magnitude (≈ 0.4 per decade) held for Cramér.
  - At ε = 0.05 the random increments are 0.19 / 0.17 and 0.22 / 0.14: smaller, as predicted, still ≥ 5× ζ's 0.042 / 0.024.

## (B1) Brandt graph, cusp Hecke Euler product at ℓ on u = ℓ^{−½−ε}e^{iφ} (T4)
- **Checks.** Sage `BrandtModule(p).hecke_matrix(ℓ)` has rows summing to ℓ + 1 and d-reversibility defect 0. The cusp count H − 1 = dim S₂(Γ₀(p)) at all four levels: 84, 417, 1668, 4168 (50021 included: 71 s). max|a_j|/2√ℓ = 0.989 … 0.9997, inside the Ramanujan bound.
- **ε = 0: convergence at every level, rate 1/M, constant ∝ H.** This is the registered B1a.
  - Fitted exponent κ: −0.96, −1.00, −1.04, −0.93, −0.87, −1.05.
  - Constant C = median_φ err·M: 77, 90 (H = 84, ℓ = 2, 3); 490, 501 (417); 1094 (1668); 3135 (4168). So C/H = 0.66 – 1.20.
  - The M needed for error ≤ 0.01 (median over 8 angles) is 8.7e3, 1.7e4, 4.4e4, 5.9e4, 1.3e5, and > 1.8e5 at 50021. M₀.₀₁/H = 80 – 200: it grows linearly in H, so it is not uniform in the level.
  - The prime cut (over closed geodesics, virtual cusp counts by Möbius) equals the Λ-cut to ≤ 3e−12.
- **ε > 0: geometric.** At ε = 0.01 the error is ≤ 0.01 from M = 369 – 750, and at ε = 0.05 from M = 75 – 178, at every level. The error floor is 1e−13 … 7e−12.
- **Controls.**
  - (c1) Five Kesten–McKay random spectra per level give the same C (62–125, 39–90, 303–1325, 233–599, 875–2186, 2296–8619) and the same M₀.₀₁. The convergence is finiteness plus |α| = √ℓ, not arithmetic.
  - (c2) One eigenvalue moved off the circle (|α| = ℓ^{½+0.05}) diverges: error 0.7 – 74 at M = 178, and 1e22 – 1e39 at M = 1778 (ε = 0 and 0.01). At ε = 0.05, where that eigenvalue sits exactly on |αu| = 1, the error stalls at 0.035 – 0.06 and then overflows.
  - (c3) With the photon (ℓ + 1) kept, the m-th term has size ℓ^{m/2}/m (10^148 at m = 1000 for ℓ = 2): the pole, exactly as for ζ.

## (B2) Level rows → targets (T5; cached rows of 5003, 20021, 50021, NMAX 7560 / 34275 / 214419)
- **(B2a) The window identity holds, and it is the only agreement.** The level's log-coefficients b(n) equal L(η)'s (η row) and the window series ζ_K(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s})'s (photon row) to ≤ 4e−15 for n < N₀ = 47, 186, 464. The first deviating coefficient is exactly n = N₀ at all three levels and for both rows.
  - X_tol / N₀ (the first x where the partial-log error exceeds 0.01 at some t, ε = 0) is **1.00, 1.00, 1.00**.
  - Against ζ_K itself the photon row fails at x = 3 (the window factor 3^{−s}).
  - Registered: excluded from POS as a coefficient identity.
- **(B2b) Beyond the window.**
  - The fitted growth exponent of max|c(n)| per dyadic block is 0.63 / 0.68 / 0.60 for the η row and 1.20 / 0.97 / 1.02 for the photon row (the photon row's Eisenstein weight 216/(p − 1) enters at N₀). So the level's own series is not an Euler product that converges on the line.
  - The error at NMAX (ε = 0, median over t [max]) is 2.0 [6.8], 0.92 [8.9] and 0.43 [2.8] for the η row, and 1.4e2, 3.0e2 and 1.7e3 for the photon row. At ε = 0.05 it is 1.3 / 0.61 / 0.28 (η) and 92 / 1.8e2 / 9.2e2 (photon).
  - **Post hoc (not registered; `db_rows_posthoc.py`):** sup_{x ≤ cN₀} max_t e(x) for the η row:

    | c | 5003 | 20021 | 50021 |
    |---|---|---|---|
    | 1.5 | 0.51 | 0.35 | 0.26 |
    | 10 | 1.53 | 1.86 | 1.56 |
    | 100 | 4.35 | 3.87 | 6.06 |

    So the error at a fixed multiple of the window does not decrease in p, except just past the edge (c = 1.5), where the first extra terms carry weight N₀^{−½}.
  - At a common x the error decreases with p (7560: 7.7 / 3.5 / 1.8), but only because N₀ grows: the tautology again.
  - Prediction (B2b): "X_tol/N₀ ≤ 1.5, not growing" held. The registered growth mechanism (β* ≥ ½ + δ_p from strip zeros) was not tested directly: the measured exponent is the coefficient growth, not a located zero.
- **(B2c) Control.** Five rows with the beyond-window part replaced by random signs × |S(n)| give growth exponents 0.52 – 0.66 and X_tol/N₀ = 1.00 everywhere. On scaled windows c = 10 they give 1.6 – 2.9, against the arithmetic 1.5 – 1.9. The arithmetic row is at most marginally closer than a random one beyond the window.

## The POS/NEG rule, applied
- **POS** would need the level objects' partial products on the line to approach the target with an error decreasing in p, uniformly for x ≤ X(p) → ∞, beyond the coefficient window. Measured:
  - X(p) = N₀ exactly, which is the window.
  - The scaled-window sup error is flat in p.
  - The level's own products diverge beyond N₀.
  - B1's convergence is real but automatic (random spectra do the same), and its constants grow with H.
- **NEG**, as predicted. What the finite side has (finitely many eigenvalues, so conditional convergence with constant ∝ H) is exactly what ζ lacks. On ζ's side the convergence after pole removal is the slow ~1/log x decay with O(1) fluctuations (Deep RH ⟺ ψ(x) − x = o(√x log x)), which no finite level's constant controls.

## The sealed Euler-product doors (closing_shot §4, §5; `Solutions/S_RH_Shot_zeta_ne_zero_of_eulerProduct_converges.lean`, `..._goldenRH_of_eulerProduct_converges.lean`, `..._zeta_ne_zero_of_goldenEulerProduct.lean`)
- **Their hypothesis is unconditionally false, so the theorems are vacuous.** The hypothesis is that ∏_{p<N}(1 − p^{−s}) converges locally uniformly on Re s > ½ (resp. the ℚ(√5) product).
- The argument, registered in proposal §0 (D1) and confirmed numerically by (A):
  - At real σ ∈ (½, 1), Σ_p p^{−σ} = ∞ (for ℚ(√5), Σ over the split primes), so the products tend to 0 and the limit g vanishes on (½, 1).
  - g is holomorphic on the connected half-plane, so g ≡ 0 by the identity theorem.
  - But g(2) = 1/ζ(2) ≠ 0.
- Off the real axis the modulus oscillates like exp(±Re li(x^{1−s})), which is unbounded (D1: e^{48} at 10^8).
- So the doors are sound Lean (they prove nothing false), but no supply can ever meet them. The convergent object on Re s > ½ under RH is the Dirichlet series Σ μ(n)n^{−s}, not the Euler product. A pole-normalised door (exp(−li(x^{1−s}))·∏(1 − p^{−s})) would be the RH-strength statement.
- A Lean disproof of the hypothesis looks short: Mathlib has the divergence of Σ 1/p and the door's own identity-theorem lemma. It was not written: no .lean edits in this run.

## Scoring of the registered predictions
- **Held:**
  - D1 (all ε).
  - D2: magnitudes, κ ranges, and ε = 0.01 ≈ 0.
  - N: pass.
  - B1a: rate −1, C ∝ H, M₀ ∝ H.
  - B1b: geometric.
  - Controls c1, c2, c3 as registered.
  - B2a: identity, n = N₀ first deviation.
  - B2b: X_tol/N₀ ≤ 1.5.
  - B2c: same class.
  - cA1/cA2: no convergence at ε = 0, Cramér ≈ 0.36 per decade.
  - Overall NEG.
- **Not as registered:**
  - The B2b mechanism ("β* from strip zeros") is unmeasured.
  - The photon row grows faster than predicted (exponent ≈ 1, Eisenstein, not strip zeros).
- **Also held:** at ε = 0.05 the registered "extra factor ≈ 0.4 at 10^8" measured 0.027/0.068 = 0.39 (ζ).
- **Fixes during the run, before any result was read as final** (first-pass outputs kept in the scratchpad):
  - The ζ_K factor at p = 2 (inert) was dropped by the ramified class. It was fixed, and (A) was rerun in 42 s.
  - B1's −log(1 − u^m)/u^m lost accuracy at |u^m| ≈ 1e−16 (complex log1p), which put a constant offset on the prime cut. A series was used below 1e−4, and B1 was rerun.
