# deep_bridge — proposal (written before any computation of this experiment; 2026-10-30, written 18:00–18:09 EDT, committed 18:09)

Tom: "the only way to solve is deep RH and finding that connection between fields of math"; "go deep and do both".
Question: do partial Euler products on (or just right of) the critical line converge — for ζ (and the targets L(η),
ζ_K, K = ℚ(√−3)) and for finite Brandt-level objects — and does the finite-level convergence transfer to the target?
No computation was run before this file (no timing probe; only `ls` of the cached rows and reading prior receipts).
Python: `sage -python` (Sage 10.9: numpy, mpmath, PARI). Scripts `compute/sage/deep_bridge/`, outputs in this folder.
Heights t ∈ {10, 17, 23, 35, 51, 100, 250, 1000}; s = ½ + ε + it, ε ∈ {0, 0.01, 0.05}; the distance from t to the
nearest ordinate of the relevant L-function is reported per height.

## 0. A derivation registered before computing (it decides what "convergence to ζ(s)" can mean)
Perron + integration in s (horizontal path at height t; −E₁ principal branch):
  Σ_{n≤x} Λ(n) n^{−s}/log n = log ζ(s) + li(x^{1−s}) + Σ_ρ E₁((s − ρ) log x) + (trivial zeros, O(x^{−2−σ})),
  li(x^{1−s}) := −E₁((s − 1) log x),  |li(x^{1−s})| ≈ x^{1−σ}/(|s − 1| log x).
And log P_x(s) (product over p ≤ x) = the Λ-sum + Σ_{p ≤ x < p^k} p^{−ks}/k (the k = 2 part is O(1/(t log x)) on σ = ½).
Consequences, registered as predictions:
- (D1) **The plain partial Euler product of ζ diverges at every σ ∈ (0, 1)**, including σ = ½ + 0.01 and ½ + 0.05: the
  pole term li(x^{1−s}) has modulus ≈ x^{1−σ}/(|t| log x) → ∞ (at t = 10, x = 10^7: ≈ 20 at ε = 0, ≈ 9 at ε = 0.05), so
  |log P_x − log ζ| grows like x^{½−ε}/log x and P_x/ζ oscillates between e^{±O(x^{½−ε}/(t log x))}. The brief's "for ε > 0
  convergence to ζ(s) should already be visible" is predicted FALSE for the plain product, true only after dividing out
  exp(li(x^{1−s})) (the photon/pole). The same holds for ζ_K (same pole term) and does not apply to L(η) (entire).
  Corollary (registered, to be checked by the numbers, not a proof here): the hypothesis of the sealed §4 door of
  `dag/plans/2026-10-29_closing_shot.md` — ∏_{p<N}(1 − p^{−s}) converges locally uniformly on Re s > ½ — is false
  unconditionally (at real σ ∈ (½, 1) the product tends to 0 since Σ p^{−σ} = ∞, while the door's own lemma forces
  g·ζ = 1 there by continuity from the upper quadrant; and off the axis the modulus oscillates without bound). The door
  theorem is then vacuously true and supplies nothing. §5 (ζ_{ℚ(√5)}, also with a pole) the same.
- (D2) Pole-normalised error E_ζ(x; s) := log P_x(s) − log ζ(s) − li(x^{1−s}) (imaginary part reduced mod 2π):
  ε = 0: E = O(1)/log x with an O(1) factor that fluctuates (Σ_γ x^{i(γ−t)}/(i(t − γ)) plus the k = 2 cutoff term);
  predicted |E| ∈ [0.02, 0.5] at x = 10^7, decreasing on average like (log x)^{−1} (fitted exponent of |E| against log x in
  [−1.5, −0.5] over x ∈ [10^3, 10^8]; individual x can be far off). ε = 0.01: indistinguishable from ε = 0 at these x
  (x^{−0.01} ≥ 0.83). ε = 0.05: |E| ≈ x^{−0.05}·(ε = 0 size) — an extra factor ≈ 0.4 at 10^8, not a clear power law.
  Meaning: on these ranges "Deep RH" is visible only as a slow 1/log x decay; it cannot be separated numerically from
  "bounded fluctuation × 1/log x" (Deep RH ⟺ ψ(x) − x = o(√x log x)).
- (D2′) Same for L(η) = ζ_{ℚ(∛2)}/ζ (no pole term): E_η = log P^η_x − log L(η, s) ~ 1/log x; and ζ_K (pole-normalised).
- (N) Normalisation check (gate for trusting D2): the Λ-cut version against the zero sum with the first zeros of ζ
  (PARI `lfunzeros`, T = 1000, both signs) at x ∈ {10^4 + ½, 10^5 + ½, 10^6 + ½} (non-integers), s = ¾ + 17i and ½ + 17i:
  pass if |difference| ≤ 0.05 at σ = ¾ (tail of the zero sum ~ x^{−1/4}·log T/(T log x)); at σ = ½ reported only.

## 1. (B1) The finite Brandt graph: cusp Hecke Euler product at ℓ on its critical circle
Levels p = 1013, 5003, 20021 (50021 if B(2) finishes in < 5 min). Sage `BrandtModule(p).hecke_matrix(ℓ)`, ℓ = 2 (and 3 at
1013, 5003); d-symmetrised, eigenvalues; the trivial eigenvalue ℓ + 1 (the photon: α = ℓ, β = 1) removed; cusp angles
a_j = 2√ℓ cos θ_j. Checks: H − 1 = dim S₂(Γ₀(p)); max |a_j| ≤ 2√ℓ (Eichler–Shimura–Deligne).
Object: L_c(u) = Π_j (1 − a_j u + ℓu²)^{−1} on u = ℓ^{−½−ε} e^{iφ}, φ on 8 fixed angles {0.3, 0.7, 1.1, 1.5, 1.9, 2.3, 2.7, 3.1}.
"Primes" of the graph = closed geodesics: virtual cusp prime counts π_c(m) = (1/m) Σ_{d|m} μ(m/d) N_c(d),
N_c(d) = Σ_j (α_j^d + β_j^d); partial Euler product Π_{m ≤ M} (1 − u^m)^{−π_c(m)} (and the Λ-cut Σ_{m ≤ M} N_c(m)u^m/m),
M ≤ 2·10^5; exact limit −Σ_j log(1 − α_j u) + log(1 − β_j u). Predictions:
- (B1a) ε = 0: convergence at every level, error ≈ C_p/M once M ≫ M₀(p), with C_p and the onset M₀ both growing like the
  number of angles H ≈ p/12 (nearest |φ ± θ_j| ~ π/H; error ~ |Σ_j e^{iMψ_j}/(M(1 − e^{iψ_j}))|). Fitted exponent of the
  error in M over M ∈ [10H, 2·10^5]: −1 ± 0.2. Not uniform in p: the M needed for error ≤ 0.01 grows ≥ linearly in H.
- (B1b) ε > 0: geometric, ≈ ℓ^{−εM}·C_p.
- Controls: (c1) H − 1 angles i.i.d. from the Kesten–McKay law of ℓ (numpy seed 20261030, 5 draws) — identical
  convergence (it is finiteness + |α| = √ℓ, not arithmetic); (c2) one cusp eigenvalue moved off the circle,
  |α| = ℓ^{½+0.05} — divergence like ℓ^{0.05M}/M (a "zero off the line"); (c3) the photon left in — divergence like ℓ^{M/2}/M.

## 2. (B2) Level rows → L(η), ζ_K
Rows: the cached η row S = G[1][1] and photon row G[0][0] of `brandt_rows/rows_<p>.npz` at p = 5003, 20021, 50021
(NMAX 7560, 34275, 214419; read in place). 1013 is not used for B2: its window is N₀ − 1 = 9 terms. Formal Euler-product
proxy of a row a: b(n) = c(n)/log n with c = pcore `logderiv_coeffs` (−F′/F, F = Σ a(n)n^{−s}/a(1)), level partial log
product L_p(x; s) = Σ_{2≤n≤x} b(n) n^{−s}. For a multiplicative a this is the Λ-cut Euler product. Targets: η row → L(η)
(b_η = Λ_η/log); photon row → its window series ζ_K(s)(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}) and ζ_K itself.
Registered facts / predictions:
- (B2a) Window identity: b_S(n) = b_η(n) exactly for n < N₀ = ⌊p/108⌋ + 1 (= 47, 186, 464), since S = 6a_η there; so
  e_p(x) := |L_p(x; s) − L_η(x; s)| = 0 (≤ 1e−12) for x < N₀ at every s: an exact match whose X(p) = N₀ → ∞.
  **This is a coefficient identity, not convergence; it is registered as not counting toward POS.**
- (B2b) Beyond the window b_S(n) grows like n^{β*−1}·(oscill.) with β* = the largest real part of a zero of the plain
  series D_S, which is ≥ ½ + δ_p with δ_p the strip-zero displacement (positive_chase: δ ≈ 0.216 / 0.571 / 0.103 at
  5003 / 20021 / 50021), so L_p(x; ½ + ε + it) grows like x^{β* − ½ − ε}: the level's own partial products diverge on the
  line and at ε = 0.05; e_p(x) jumps at x = N₀ and grows; X_tol(p) (first x with e_p > 0.01, any of the 8 t's) / N₀ ≤ 1.5
  at every level and does not grow with p. The photon row the same (its Eisenstein weight 216/(p − 1) and cusp part enter
  at n ≥ N₀).
- (B2c) Control: the beyond-window part of the row replaced by random signs times |S(n)| (seed 20261030, 5 draws):
  the same divergence class (the arithmetic row is not better than a random one beyond the window).

## 3. Controls for (A)
- (cA1) Cramér primes: n ≥ 3 kept with probability 1/log n (seed 20261030, 3 draws), x ≤ 10^7; pole-normalised by
  ∫₂^x u^{−s}/log u du. (cA2) Steinhaus: f(p) = e^{2πiU_p} on the true primes, no pole term. Measure: increments
  |E(x₂) − E(x₁)| over [10^5, 10^6], [10^6, 10^7] against ζ's. Prediction: at ε = 0 the random increments stay ≈ √(log log
  x₂ − log log x₁) ≈ 0.4 per decade (no convergence: variance Σ 1/(p) diverges), ζ's shrink like 1/log x (≤ 0.15); at
  ε = 0.05 the random increments shrink too (variance Σ p^{−1−2ε} converges).

## 4. POS / NEG rule (Tom's, registered verbatim in meaning) and how it is applied
"The finite levels carry Deep-RH-type convergence that transfers to ζ (or ζ_K)":
- POS = the level objects' partial products on the line approach the target's with an error that decreases in the level
  uniformly for x up to some X(p) → ∞. NEG = no such approach (the error does not decrease, or X(p) does not grow).
- Applied as: the window identity (B2a) is excluded (registered above); POS needs X_tol(p)/N₀ growing with p, or the
  level's own products converging on the line beyond N₀ with an error to the target that decreases in p. B1 has no
  target in ζ; it enters only as "the level carries Deep-RH-type convergence" (predicted yes, automatically) and through
  whether its constants are uniform in p (predicted no).
- **Prediction: NEG.** Finite levels carry the convergence (B1, automatic, rate C_p/M with C_p ∝ H), the targets show
  only slow 1/log x decay after pole normalisation (A, D2), and the bridge objects (B2) match only on the window and
  diverge beyond it like x^{δ_p}, δ_p not → 0. Plus (D1): the plain Euler product of ζ diverges for every ε here, so the
  §4 door hypothesis is false.

## 5. Size, time, files
Cap: 75 min wall clock from 17:58 EDT (≈ 19:13). A single computation > 5 min ⇒ shrink (fewer levels / smaller M or x), said
in RUN.md. Primes to 10^8 by a numpy sieve (A); controls to 10^7. Brandt matrices / eigenvalues cached in the session
scratchpad (`deep_bridge/`, not in git), sha256 in RUN.md. Post-hoc additions labelled.
