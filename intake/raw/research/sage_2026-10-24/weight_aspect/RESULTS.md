# K3: is the archimedean place of the Brandt family in the weight aspect? (2026-10-24)

Question (Tom's W1): the Brandt level p supplies L(η)'s prime comb exactly on its window N = p // 108 but no archimedean
term. Hypothesis tested: the archimedean place lives in the weight aspect, and the Hecke pencil 1 − λz + qz² is the weight
kernel. Scripts, logs and rerun commands: `README.md`. Every number below names its script.

**Caveats, binding.** Windows are short (L = log N = 3.83, 5.22, 6.14), spans are 6-dim ("thesis") and 16-dim ("cosine")
from `../joint_weil`. W_η is fixed by L(η)'s zeros below height ≈ 40 (joint_weil caveat). Nothing here is information
about high zeros.

## What receipts 220 and 221 computed (read first: `thesis_final/16_riemann_hypothesis/sage/220_*.sage, 221_*.sage`, `_out/22[01]_*`, `proof.md` 20783–20990)

* **220 / 220b (2026-08-24).** S_p(g) = (12/(p−1)) Σ_{n ≤ e^L, p∤n} Λ(n) n^{−1/2} A_g(log n) Tr(T_n | S₂(Γ₀(p))), with Λ = ζ's von
  Mangoldt function, carrier g = cosh(w/2) on |w| ≤ L/2, L = 4, Tr S₂ = Tr Brandt − σ₁(n). This is the **unweighted
  (trace) average over the whole cusp space**, normalised by the mass. Levels 101 … 5987: S_norm = 4.81, 6.64, 5.32, 4.80,
  0.90, 2.40, 2.28, 2.76, 2.75 (p ≤ 1999), then 3.507, 2.739, 2.805, 2.867 (p = 2999 … 5987), approaching from below the
  Eichler–Selberg identity channel T(g) = Σ_{m² ≤ e^L} Λ(m) A_g(2 log m)/m = 2.9499 (gap 0.211 → 0.146 → 0.083). None of
  the candidates W = 0.1467, W − pole, arch − 2comb, −2comb, pole + arch, arch was the limit.
* **221.** The same S_p at window x = p^θ: θ = ¼ remnant S − T → 0.002 by p = 9973; θ = 0.4 and ½ remnants also die
  (θ = ½: −0.199, −0.186, −0.108, about p^{−1/2}), matched at 73–96 % by the class-number channel split
  S − T ≈ χ-part − λ-part (221b). Re-priced: the elliptic channel survives only at x ≍ p.
* Their reading: the mass-normalised cuspidal Hecke trace at fixed window keeps only the identity channel; pole and
  arch can appear only in the joint limit x ≍ p. Later (proof.md 26700–26840, W1/W3, 2026-09-02): the level-p
  scattering channel is its own conductor divergence −(log p)/π, and "a witness whose limit is W needs the
  archimedean place in the family — the weight aspect". This K3 test is that untested design.

In this note's terms (item 3): the unweighted family average has Λ_U(q²) → (1/q − 1) log q (Serre's p-adic Plancherel
measure, i.e. 220's identity channel) and the harmonic average has Λ_H(q²) = −log q exactly for k ≥ 4 (Sato–Tate).

## Conventions

* Weil form, thesis normalisation (`../joint_weil/joint_weil.py`, imported): W(g_i ⋆ g̃_j) = Pole + Arch − Comb,
  Arch = (1/π)∫₀^∞ ĝ_iĝ_j k(τ)dτ, Comb = 2Σ_{n<N} Λ(n) n^{−1/2} A_ij(log n). Generalised eigenvalues against the L² Gram A0
  (Rayleigh quotients W(g)/‖g‖²); Frobenius norms in L²-orthonormal coordinates; κ = number of eigenvalues < −3e−8.
* W_η: Γ_ℂ(s), conductor 108, k_108(τ) = 2 Re ψ(½ + iτ) + log(108/4π²) (`arch108`), Λ_η from `lambda_<p>.json`, no pole.
* Weight-k newform f of level p (`../pentagonal_rows` convention, extended): L(f, s + (k−1)/2), Γ_ℂ(s + (k−1)/2),
  k_k(τ) = 2 Re ψ(k/2 + iτ) + log(p/4π²) (`arch_general(win, p, [(k−1)/2, (k+1)/2])`), normalised Satake roots |α| = |β| = 1,
  Λ_f(q^m) = (α^m + β^m) log q = (a_f(q^m) − q^{k−1} a_f(q^{m−2})) q^{−m(k−1)/2} log q, no pole.
* Brandt module (`brandt_decomp.sage`, as `../pontryagin_index/pencil_level.sage`): B(n) = `hecke_matrix(n)` = M(n)U^{−1},
  U = diag(u_b), u_b = |O_b^×|; Eichler product ⟨x, y⟩ = x*U^{−1}y. η row P = Σ_k ω^k e_{x_k} on the three D = −108 CM cells,
  P̃ = UP, S(n) = ⟨P̃, B(n)P̃⟩ = P*M(n)P = G_η(n). w_f = |⟨P̃, f⟩|²/⟨f, f⟩.

## (1) The identity, exact; the trace formula (`es_identity.sage`, `es_lib.sage`, `es_check_k8_167.sage`)

**Identity.** With p_k(t, n) := (ρ^{k−1} − ρ̄^{k−1})/(ρ − ρ̄), ρ + ρ̄ = t, ρρ̄ = n (the Eichler–Selberg elliptic weight),

  Σ_{k≥2} p_k(t, n) x^{k−2} = 1/(1 − t x + n x²),

so at (t, n) = (λ, 2) the generating function is 1/`WilsonPencil.pencil λ x`. Sage, exact in ℚ[t, n] (all True):
coefficients of 1/(1 − tx + nx²) = p_k from the recursion p₁ = 0, p₂ = 1, p_{k+1} = t p_k − n p_{k−1} for k ≤ 60; p_k equals the
closed form in ℚ(t, n)[ρ]/(ρ² − tρ + n) for k ≤ 60; equals the Gegenbauer sum Σ_j (−1)^j C(k−2−j, j) t^{k−2−2j} n^j for k ≤ 60 and
n^{(k−2)/2} U_{k−2}(t/2√n) (symbolic ring) for k ≤ 24; (1 − tx + nx²)Σ_{k≤61} p_k x^{k−2} ≡ 1 mod x⁶⁰ (the recursion makes this
hold for all k); the z-series of 1/(1 − λz + 2z²) has z^{k−2}-coefficient p_k(λ, 2), k ≤ 16. p₂…p₆ = 1, t, t² − n, t³ − 2tn,
t⁴ − 3t²n + n². The elliptic range t² < 4n of the trace formula is exactly det M_λ = (4q − λ²)/4 > 0, the positive-metric
range of `WilsonPencil`. Note p₁ ≡ 0: the generating function starts at weight 2 and has no weight-1 term.

**Trace formula used** (Cohen 1977; Cohen–Strömberg Thm 12.4.11; trivial character χ₀ mod N, k ≥ 2 even, any n ≥ 1):
Tr(T_n | S_k(Γ₀(N))) = A1 + A2 + A3 + A4,
* A1 = n^{k/2−1} χ₀(√n) (k−1)/12 ψ(N) if n is a square, else 0; ψ(N) = N Π_{ℓ|N}(1 + 1/ℓ);
* A2 = −½ Σ_{t² < 4n} p_k(t, n) Σ_f h_w((t² − 4n)/f²) μ(t, f, n), f over f² | t² − 4n with (t² − 4n)/f² ≡ 0, 1 mod 4,
  h_w = class number of that discriminant with h_w(−3) = 1/3, h_w(−4) = 1/2,
  μ(t, f, n) = ψ(N)/ψ(N/N_f) · #{x mod N : (x, N) = 1, x² − tx + n ≡ 0 mod N·N_f}, N_f = gcd(N, f);
* A3 = −½ Σ_{d|n} min(d, n/d)^{k−1} Σ_{τ|N, gcd(τ,N/τ) | n/d − d} φ(gcd(τ, N/τ)) χ₀(y_τ), y_τ ≡ d mod τ, y_τ ≡ n/d mod N/τ;
* A4 = Σ_{t|n, gcd(N, n/t)=1} t if k = 2, else 0.
(For N = p, p ∤ n: μ = 1 + ((t² − 4n)/p) when p ∤ f, A3 = −Σ_{d|n} min(d, n/d)^{k−1}.)

| p | k = 2: dim, Tr T₂ | k = 4 | k = 6 | k = 8 | ES = Sage, n = 1..20 |
|---|---|---|---|---|---|
| 11 | 1, −2 | 2, 2 | 4, −4 | 6, −8 | all 4 weights, 20/20 each (incl. n = 11 = p) |
| 23 | 2, −1 | 5, 0 | 9, 0 | 13, −16 | all 4 weights, 20/20 each |
| 167 | 14, 1 | 41, −2 | 69, −2 | 97, −2 | k = 2, 4, 6 vs `CuspForms(Gamma0(167), k).hecke_matrix(n).trace()`, 20/20; k = 8 vs the sign-+1 cuspidal modular symbols (same Hecke module), 20/20 |

Exact agreement in every cell (rational arithmetic, 240/240). The (167, 8) cell: `CuspForms(...).hecke_matrix` in the
q-expansion basis took 226 s at k = 6 and did not finish k = 8 in the time budget; `es_check_k8_167.sage` uses modular
symbols instead (1.5 s). Beyond n = 20 (`weight_tower.sage`): ES = Sage at n = 37, 43, 167 (= p, U_p), 181 for k = 2, 4, 6,
p = 167. ES traces then feed item (3) for all prime powers n < 185, k ≤ 12.

**Verdict (1): consistent, exact.** The pencil is the generating function of the trace formula's elliptic weights, and the
Ramanujan range of the pencil metric is the elliptic range. The identity holds for k ≥ 2 only; weight 1 carries p₁ = 0.

## (2) The η row's own Weil form at weight 2 (`brandt_decomp.sage`, `row_weil.py`)

**Normalisations.** S(1) = ⟨P̃, P̃⟩ = P*UP = Σ_k u_{x_k} = 3 cells × 2 units = **6**; S(n) = G_η(n) = 6 a_η(n) for n < N (exact,
`../brandt_rows`), a_η the weight-1 coefficients of η(6z)η(18z). Σ_f w_f = 6 (5.999999999999999 / 6.0000000000000 numerically);
photon weight |⟨1, P̃⟩|²/⟨1, 1⟩ = 1e−34 (Σ_k ω^k = 0); mass ⟨1, 1⟩ = (p − 1)/24 = 208.08 (5003), 834.17 (20021). So W_row/6 is a
weight-1-normalised probability average of the weight-2 Weil forms: Σ_f (w_f/6) a_f(n) = a_η(n), with |a_f(q)| up to 2√q.

**Eigen-decomposition.** p = 5003 (H = 418): Sage Brandt matrices T_q for all 14 primes q < 46 (independent Hecke
eigenvalues), eigenbasis of a generic combination of T₂, T₃, T₅ (min gap 1.3e−5), residuals ‖T_q z − a z‖ ≤ 3e−10. p = 20021
(H = 1669): T₂, T₃, T₅ from Sage (residual ≤ 2e−10, min gap 1.2e−6), a_f(q) for q ≥ 7 from 5007 θ-columns as ⟨f, B(q)P̃⟩/⟨f, P̃⟩
(checked against the matrices at q = 2, 3, 5: ≤ 3e−9). Ramanujan max |a_f(q)|/2√q = 0.9993 (5003), 0.99977 (20021). The η row
is spread over the whole cusp space: forms with w_f > 6e−6: 405/417 and 1594/1668; participation ratio (Σw)²/Σw² = 130, 482;
largest w_f/6 = 0.026, 0.0085.

**Λ_row from S alone (exact formula).** Since α^m + β^m = (a_f(q^m) − q a_f(q^{m−2})) q^{−m/2} is linear in the a_f,

  Λ_row(q^m) = (S(q^m) − q S(q^{m−2})) q^{−m/2} log q,  S(q^{−1}) := 0,  i.e.  Λ_row/6 = (a_η(q^m) − q a_η(q^{m−2})) q^{−m/2} log q,

against Λ_η(q^m) = (a_η(q^m) − χ₋₃(q) a_η(q^{m−2})) log q (χ := 0 at q = 2, 3, where L(η) has trivial Euler factors).
Check against Σ_f w_f (α_f^m + β_f^m) log q with α, β the roots of X² − (a_f(q)/√q)X + 1 from the eigenvalues: max deviation
6.2e−13 (5003, 21 prime powers), 8.6e−12 (20021, 56 prime powers).

**The comb mismatch, prime by prime** (`row_weil.json` "Lambda table"; split diff = normalisation part (q^{−m/2} − 1)a_η(q^m)log q
+ X² part −(q^{1−m/2} − χ(q))a_η(q^{m−2})log q):

| n | Λ_row/6 | Λ_η | diff | normalisation part | X² part |
|---|---|---|---|---|---|
| 4 = 2² | −0.693 | 0 | −0.693 | 0 | −0.693 (−log 2: q X² at q = 2, absent in L(η)) |
| 7 | −0.736 | −1.946 | +1.210 | +1.210 | 0 |
| 9 = 3² | −1.099 | 0 | −1.099 | 0 | −1.099 |
| 13 | −0.711 | −2.565 | +1.854 | +1.854 | 0 |
| 19 | −0.676 | −2.944 | +2.269 | +2.269 | 0 |
| 25 = 5² | −1.288 | +3.219 | −4.506 | −1.288 | −3.219 (q = 5 vs χ(5) = −1) |
| 31 | +1.234 | +6.868 | −5.634 | −5.634 | 0 |
| 37 | −0.594 | −3.611 | +3.017 | +3.017 | 0 |

At a prime, Λ_row/6(q) = Λ_η(q)/√q (the averaged Dirichlet series is L(η, s + ½), not L(η, s)); at a prime square,
Λ_row/6(q²) = (a_η(q²)/q − 1) log q → −log q, against Λ_η(q²) = (a_η(q²) − χ(q)) log q ∈ {0, ±2 log q}. Largest single-prime
contributions to the comb difference (max |gen. eig|, thesis span): q = 31 (0.96–1.01), 43 (0.96), 5 (0.85–0.90), 127, 109.

**Term-by-term comparison** (generalised eigenvalue min … max [signature (+, −, 0)]; full lists in `row_weil.json`):

| p | N | span | Arch_p − Arch_108 | Γ-shift part | Comb_row/6 − Comb_η | W_row/6 min | W_η min | W_row/6 − W_η | its signature | (W_row/6 − W_η) − cond. term |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | thesis | 3.839 … 5.155 | 0.003 … 1.320 | −1.68 … 1.54 [2,4,0] | 5.017 | 3.9e−4 | 2.310 … 5.712 | [6,0,0] | [4,2,0] |
| 5003 | 46 | cosine | 3.836 … 5.164 | 0.0004 … 1.328 | −1.78 … 1.98 [8,8,0] | 5.013 | 3.0e−4 | 1.857 … 5.795 | [16,0,0] | [8,8,0] |
| 20021 | 185 | thesis | 5.228 … 6.833 | 0.006 … 1.610 | −3.45 … 2.98 [2,4,0] | 5.934 | 1.3e−6 | 2.299 … 8.702 | [6,0,0] | [4,2,0] |
| 20021 | 185 | cosine | 5.223 … 6.837 | 0.0007 … 1.615 | −3.63 … 3.06 [7,9,0] | 5.926 | 5.8e−10 | 2.195 … 8.881 | [16,0,0] | [9,7,0] |

* **Arch_row/6 − Arch_η = log(p/108)·A0 + Γ-shift**, exactly (kernel log(p/108) + 2 Re[ψ(1 + iτ) − ψ(½ + iτ)]). The
  conductor term is log(p/108) = 3.836, 5.222 times the **L² Gram** (every generalised eigenvalue equal to log(p/108)), not a
  rank-one M₀M₀ᵀ term. The Γ-shift kernel lies in (0, 4 log 2] and decays like τ^{−2}: PSD, eigenvalues 0.0004 … 1.33.
  Arch_p itself is positive definite (min 4.39); Arch_108 has one negative direction (−0.74).
* **κ:** κ(W_row) = 0, κ(W_η) = 0, κ(W_row/6 − W_η) = 0 at both levels and spans. **W_row/6 − W_η is positive definite:
  the level's form dominates the limit's by at least 1.86‖g‖² (min generalised eigenvalue 1.86–2.31).** The domination is
  carried by the conductor term; with it removed the difference is indefinite (2–9 negative directions), the comb
  difference being indefinite at every level.

**Verdict (2).** The row's own Weil form is not W_η. Σ_f w_f W_{L(f)} has the right *linear* data (S = 6a_η) but
different log-derivative data (Λ_row ≠ Λ_η: a q^{−1/2} shift at primes and q X² against χ(q) X² at prime squares), a
weight-2 Γ-factor shifted by ½, and conductor p. Its archimedean term is log(p/4π²) + 2 Re ψ(1 + iτ), larger than η's by
log(p/108)·(L² norm) plus a positive Γ-shift. W_row ≥ 0 and dominates W_η; the domination is the conductor.

## (3) The weight tower at p = 167 (`weight_tower.sage`, `weight_tower.py`, `k1_extrapolation.py`)

The CM-vector construction is weight 2 (Brandt module of scalar functions); it was **not** transported to k > 2 (Gross's
higher-weight Brandt modules with harmonic-polynomial coefficients were not built; also N = 167 // 108 = 1, no η window at
this level). Used instead, as allowed: (U) the unweighted newform average, Λ_U from the ES traces (U_p trace on the new
space at q = p = 167 < 185; old part at k = 12 removed via 2τ(n)); (H) the harmonic average from the Petersson formula
Δ_k(1, n) = δ + 2π i^{−k} Σ_{c ≡ 0 (167)} S(1, n; c)c^{−1} J_{k−1}(4π√n/c) (moduli c = 167j, j ≤ 400 for k = 2, ≤ 120 … 60 for k ≥ 4),
Λ_H(q^m) = (Δ(1, q^m) − Δ(1, q^{m−2})) log q / Δ(1, 1). Both are exact sums over the eigenbasis; no eigenforms needed. Eigen
checks (`weight_tower.sage`): mean of T₂ eigenvalues (exact charpoly roots) = Tr/d for every k; max |λ_f(2)|/2 = 0.933, 0.971,
0.991, 0.994, 0.990, 0.997 (k = 2 … 12).

| k | dim S_k(Γ₀(167)) (new) | Δ(1, 1) | Λ_U(q²)/log q, q = 2, 3, 5, 7 | Λ_H(q²)/log q | Arch_k eig (N=46 thesis) | Comb_U eig | Comb_H eig | W_U min | W_H min |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 14 (14) | 1.0021 (trunc. ±1e−3) | −0.54, −0.67, −0.57, −0.69 | −1.01, −0.95, −1.09, −0.82 | 0.988 … 6.084 | −0.34 … 0.55 | −0.70 … 0.84 | 1.101 | 1.499 |
| 4 | 41 (41) | 1.000000 | −0.48, −0.68, −0.83, −0.86 | −1.000 | 2.480 … 6.115 | −0.49 … 0.46 | −0.83 … 0.80 | 2.742 | 2.740 |
| 6 | 69 (69) | 1.000000 | −0.52, −0.67, −0.80, −0.87 | −1.000 | 3.374 … 6.166 | −0.51 … 0.47 | −0.83 … 0.80 | 3.499 | 3.359 |
| 8 | 97 (97) | 1.000000 | −0.51, −0.66, −0.81, −0.89 | −1.000 | 4.003 … 6.234 | −0.54 … 0.47 | −0.83 … 0.80 | 4.031 | 3.834 |
| 10 | 125 (125) | 1.000000 | −0.49, −0.69, −0.81, −0.83 | −1.000 | 4.485 … 6.314 | −0.54 … 0.47 | −0.83 … 0.80 | 4.442 | 4.231 |
| 12 | 153 (151) | 1.000000 | −0.50, −0.66, −0.81, −0.86 | −1.000 | 4.876 … 6.404 | −0.53 … 0.48 | −0.83 … 0.80 | 4.785 | 4.570 |

(Serre/Plancherel predicts Λ_U(q²)/log q → 1/q − 1 = −0.50, −0.67, −0.80, −0.86; Sato–Tate predicts −1. N = 185 and the cosine
span: `weight_tower_weil.log`; same pattern, Arch_k min 0.75 → 4.87.) **How they move with k:** Arch_k rises
monotonically with k (kernel at τ = 0: 2ψ(k/2) + log(167/4π²) = 0.288, 2.288, 3.288, 3.954, 4.454, 4.854; ψ(k/2 + iτ) =
ψ(1 + iτ) + Σ_{j<k/2} 1/(j + iτ)); Comb_H is identical for all k ≥ 4 (the identity channel, Λ_H(q) = 0, Λ_H(q²) = −log q to
1e−4), Comb_U differs from it by O(1/p) fluctuations; every W_k is positive definite with min eigenvalue growing with k.
The weight aspect at fixed level moves only the archimedean term, upward, and leaves the comb at the identity channel.

**Fit of Arch_108 by Σ_k c_k Arch_k(167), k = 2 … 12** (relative Frobenius residual, L²-orthonormal coordinates):

| window, span | NNLS c_k (k = 2, …, 12) | NNLS residual | + free conductor shift | pencil c·x^{k−2}: best x, c, residual | signed LS residual (max |c_k|, Σc_k) |
|---|---|---|---|---|---|
| N = 46 thesis | 0.894, 0, 0, 0, 0, 0 | 0.170 | 0.067 (c₂ = 1.24, shift −1.65) | x = 0, c = 0.894, 0.170 | 2.2e−3 (128, 0.95) |
| N = 46 cosine | 0.931, 0, … | 0.075 | 0.038 | x = 0, 0.931, 0.075 | 1.1e−3 (120, 0.95) |
| N = 185 thesis | 0.876, 0, … | 0.231 | 0.096 | x = 0, 0.876, 0.231 | 6.1e−3 (209, 0.97) |
| N = 185 cosine | 0.923, 0, … | 0.098 | 0.052 | x = 0, 0.923, 0.098 | 3.0e−3 (128, 0.95) |

Kernel level (τ ∈ [0, 20]): NNLS picks k = 2 alone (c = 0.926), residual 0.083; signed LS 8.7e−3 with coefficients
5.97, −34.99, 113.99, −188.32, 151.61, −47.31. Every nonnegative combination is positive definite (NNLS fit min eigenvalue
0.88, 0.91, 0.66, 0.69), while Arch_108 has a negative direction (−0.74, −0.76, −1.27, −1.28): the fit cannot reproduce it.
**The source of k_108:** Arch_1(108) := arch_general(win, 108, [0, 1]) equals Arch_108 to 0 (Γ_ℂ(s) = Γ_R(s)Γ_R(s + 1)): η's
archimedean term is the k = 1 member of the same family of kernels. Lagrange extrapolation of k ↦ Arch_k(167) from k = 2 … 12
to k = 1 (weights 2.707, −4.512, 5.414, −3.867, 1.504, −0.246), plus log(108/167)A0, reproduces Arch_108 to 1.6 %, 0.7 %, 3.3 %,
1.3 %; the small signed-LS residuals are this extrapolation (alternating weights of size up to ~200).

**Verdict (3): the hypothesis fails as stated.** With nonnegative weights (in particular pencil weights x^{k−2}, best x = 0)
the best combination is the lowest weight alone and the residual is 0.08–0.23, not small, with the wrong inertia. The
archimedean term of L(η) is the weight-1 kernel 2 Re ψ(½ + iτ), reached only by analytic continuation in k to k = 1 with
signed, alternating weights; the pencil generating function has p₁ = 0, so weight 1 is not in it, and the trace formula
does not see weight 1.

## (4) The joint limit restated: does W_row/6 → W_η termwise? (`row_weil.py`)

W_row/6 is fixed by S(n), n < N, which is exact from `../brandt_rows/rows_<p>.npz`; so p = 50021 is computed in full. Skipped
at 50021: only the eigen-decomposition cross-check of item (2) (not needed for W_row).

| p | N | log(p/108) | span | ‖W_η‖ | ‖W_row/6 − W_η‖ | relative | ‖conductor term‖ | share | ‖rest‖ (Γ-shift + comb) | ‖Γ-shift‖ | ‖Comb diff‖ | min eig of difference |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | 3.836 | thesis | 9.85 | 10.57 | 1.07 | 9.40 | 0.89 | 2.84 | 1.32 | 2.44 | +2.31 |
| 20021 | 185 | 5.222 | thesis | 9.76 | 14.89 | 1.53 | 12.79 | 0.86 | 5.17 | 1.62 | 4.76 | +2.30 |
| 50021 | 463 | 6.138 | thesis | 8.78 | 17.37 | 1.98 | 15.04 | 0.87 | 5.39 | 1.78 | 4.89 | +3.23 |
| 5003 | 46 | 3.836 | cosine | 23.76 | 16.37 | 0.69 | 15.34 | 0.94 | 4.30 | 1.33 | 4.05 | +1.86 |
| 20021 | 185 | 5.222 | cosine | 22.12 | 22.99 | 1.04 | 20.89 | 0.91 | 7.70 | 1.62 | 7.44 | +2.19 |
| 50021 | 463 | 6.138 | cosine | 22.23 | 26.81 | 1.21 | 24.55 | 0.92 | 9.55 | 1.78 | 9.28 | +2.33 |

(Frobenius norms in L²-orthonormal coordinates; "share" = ‖conductor term‖/‖difference‖.) κ(W_row) = 0 at 50021 as well;
W_η's cosine-span minimum at 50021 is −3e−14 (zero to machine precision, as in joint_weil).

**Verdict (4): no termwise convergence.** ‖W_row/6 − W_η‖ grows with p (relative 1.07 → 1.53 → 1.98, thesis; 0.69 → 1.04 →
1.21, cosine). The conductor term log(p/108)·A0 is the dominant difference (86–94 %), and since N = p // 108 it equals the
window length L·A0 to 0.1 % (log(p/108) − log N = 0.007, 0.002, 0.0004). The remainder also grows (2.8 → 5.4, 4.3 → 9.6)
because the comb mismatch (q^{−1/2} at primes, −log q at prime squares) accumulates over the growing window. The difference
stays positive definite at every level.


## (3′) Coordinator change (Tom): golden levels against non-golden controls (`golden_tower.sage`, `golden_a2_all.sage`, `sqrt5_251.sage`, `golden_tower.py`)

**Tom's prediction, verbatim: "golden primes will land on exactly the window, the others won't"** — i.e. the reproduction
of the window form should be exact (residual at the noise floor) at golden levels and not at the controls.

**Golden status.** All 19 numbers are prime. a₂-test on the whole new space of S₂(Γ₀(p)) (does x² + x − 1 or x² − x − 1
divide the T₂ charpoly?): every listed golden level has x² + x − 1 (a₂ ∈ {−φ, φ⁻¹}); none of the controls 29, 71, 101, 173, 197,
257, 389, 467, 503 has either factor — **no control is golden after all**. The strict test as briefed (a 2-dimensional orbit
with that a₂) passes at 23, 67, 107, 167, 191, 199, 383, 461, 499 and **fails at 251**: there x² + x − 1 occurs squared in a
4-dimensional orbit (T₂ charpoly (x² + x − 1)²; the 17-dim orbit's field does not contain √5). Residues mod 3: golden 67, 199,
499 ≡ 1, all others ≡ 2.

**Fits per level** (k = 2 … 12, nonnegative weights, relative Frobenius residual; A: Arch_108 by Arch_k(p); B: W_η (window N,
Λ_η of lambda_5003 / lambda_20021) by Arch_k(p) − Comb_id, Comb_id = the identity channel Λ(q²) = −log q; C: the same with the
unweighted newform comb Comb_U,k(p) from the ES traces):

| p | status | A: N=46 thesis / cosine, N=185 thesis / cosine | A weights (N=46 thesis, k = 2 … 12) | B: 46t / 46c / 185t / 185c | C: 46t / 46c / 185t / 185c |
|---|---|---|---|---|---|
| 23 | golden | 0.080 / 0.056 / 0.107 / 0.067 | 1.18, 0, 0, 0, 0, 0.25 | 0.334 / 0.231 / 0.606 / 0.430 | 0.324 / 0.231 / 0.581 / 0.428 |
| 29 | control | 0.075 / 0.050 / 0.102 / 0.061 | 1.21, 0, 0, 0, 0, 0.15 | 0.327 / 0.227 / 0.600 / 0.425 | 0.341 / 0.227 / 0.530 / 0.424 |
| 67 | golden | 0.090 / 0.041 / 0.133 / 0.057 | 1.11, 0 … | 0.311 / 0.217 / 0.588 / 0.413 | 0.312 / 0.205 / 0.614 / 0.414 |
| 71 | control | 0.095 / 0.042 / 0.139 / 0.059 | 1.09, 0 … | 0.311 / 0.217 / 0.588 / 0.412 | 0.295 / 0.224 / 0.575 / 0.419 |
| 101 | control | 0.127 / 0.054 / 0.180 / 0.074 | 1.00, 0 … | 0.313 / 0.216 / 0.589 / 0.410 | 0.305 / 0.211 / 0.596 / 0.408 |
| 107 | golden | 0.133 / 0.056 / 0.186 / 0.076 | 0.99, 0 … | 0.313 / 0.216 / 0.589 / 0.410 | 0.283 / 0.212 / 0.536 / 0.406 |
| 167 | golden | 0.170 / 0.075 / 0.231 / 0.098 | 0.89, 0 … | 0.321 / 0.218 / 0.593 / 0.409 | 0.288 / 0.213 / 0.559 / 0.401 |
| 173 | control | 0.172 / 0.076 / 0.234 / 0.099 | 0.89, 0 … | 0.321 / 0.218 / 0.593 / 0.409 | 0.295 / 0.207 / 0.587 / 0.399 |
| 191 | golden | 0.180 / 0.080 / 0.243 / 0.104 | 0.87, 0 … | 0.323 / 0.219 / 0.594 / 0.409 | 0.310 / 0.220 / 0.593 / 0.410 |
| 197 | control | 0.182 / 0.081 / 0.246 / 0.105 | 0.86, 0 … | 0.324 / 0.219 / 0.595 / 0.409 | 0.302 / 0.205 / 0.589 / 0.399 |
| 199 | golden | 0.183 / 0.082 / 0.247 / 0.106 | 0.86, 0 … | 0.324 / 0.219 / 0.595 / 0.409 | 0.293 / 0.202 / 0.580 / 0.389 |
| 251 | golden (4-dim orbit) | 0.199 / 0.091 / 0.266 / 0.116 | 0.82, 0 … | 0.329 / 0.221 / 0.597 / 0.409 | 0.300 / 0.211 / 0.571 / 0.396 |
| 257 | control | 0.201 / 0.092 / 0.267 / 0.117 | 0.82, 0 … | 0.329 / 0.221 / 0.597 / 0.409 | 0.309 / 0.217 / 0.575 / 0.398 |
| 383 | golden | 0.226 / 0.106 / 0.296 / 0.134 | 0.75, 0 … | 0.338 / 0.225 / 0.602 / 0.410 | 0.320 / 0.219 / 0.594 / 0.408 |
| 389 | control | 0.227 / 0.107 / 0.297 / 0.134 | 0.75, 0 … | 0.338 / 0.225 / 0.602 / 0.410 | 0.321 / 0.216 / 0.581 / 0.399 |
| 461 | golden | 0.236 / 0.112 / 0.308 / 0.141 | 0.73, 0 … | 0.342 / 0.227 / 0.604 / 0.410 | 0.323 / 0.217 / 0.601 / 0.404 |
| 467 | control | 0.237 / 0.113 / 0.309 / 0.141 | 0.72, 0 … | 0.342 / 0.227 / 0.604 / 0.411 | 0.325 / 0.219 / 0.589 / 0.401 |
| 499 | golden | 0.240 / 0.115 / 0.312 / 0.144 | 0.72, 0 … | 0.343 / 0.228 / 0.604 / 0.411 | 0.324 / 0.218 / 0.586 / 0.394 |
| 503 | control | 0.241 / 0.115 / 0.313 / 0.144 | 0.71, 0 … | 0.343 / 0.228 / 0.604 / 0.411 | 0.321 / 0.218 / 0.586 / 0.400 |

Residual as a function of p: **golden** A (N=46 thesis) 0.080, 0.090, 0.133, 0.170, 0.180, 0.183, 0.199, 0.226, 0.236, 0.240
(p = 23 … 499); **control** 0.075, 0.095, 0.127, 0.172, 0.182, 0.201, 0.227, 0.237, 0.241 (p = 29 … 503). One smooth increasing
curve in log p, golden and control interleaved (167: 0.1697 vs 173: 0.1724; 383: 0.2256 vs 389: 0.2265). This is forced: the
archimedean matrices depend on the level only through the conductor, Arch_k(p) = Arch_k(1) + log p · A0, so fit A cannot see
any Hecke data. B and C (the full window form) sit at 0.20–0.61 for every level, golden or not; C, the only fit that sees the
level's Hecke eigenvalues (through Tr T_n), differs from B by ≤ 0.07 with no golden/control pattern.

**Prediction: fails.** No golden level reaches the noise floor (smallest residual anywhere 0.041, at p = 67, cosine N = 46,
against 0.042 at the control 71); golden and control residuals agree to the third digit at neighbouring p.

**Golden pencil values.** The golden block has a₂ ∈ {−φ, φ⁻¹}, pencil values 4q − λ² = 8 − φ² = 5.382 and 8 − φ⁻² = 7.618 at q = 2.
The fit's weight is over k, and it concentrates on k = 2 at every level (all weight on k = 2 for p ≥ 67; at p = 23, 29 a
further 0.15–0.25 on k = 12), golden or control alike. The arch fit has no dependence on λ, so the golden pencil values
cannot be where its weight sits; in the k = 2 unweighted family (fit C) the golden block carries weight 2/d = 1.0 (p = 23, the
whole space), 0.40, 0.22, 0.14, 0.13, 0.13, 4/21 = 0.19 (251, the 4-dim orbit), 0.06, 0.05, 0.05, and C's residuals show no
trace of it.

## (2′) The η row at the small golden levels (`golden_tower.sage`, `golden_tower.py`)

p ≡ 2 mod 3 golden levels and their N = p // 108: 23 (N = 0), 107 (0), 167 (1), 191 (1), 251 (2), 383 (3), 461 (4) (and the controls
29, 71, 101, 173, 197, 257, 389, 467, 503). **What the comparison can see there: only the archimedean terms.** For N ≤ 1 there is
no window (L = log N ≤ 0): nothing to compare. At 23 and 107 the three CM cells are not three distinct classes with units 2
(cells [0, 1, 1] with units [4, 2, 2]; [0, 2, 3] with units [4, 2, 2], S(1) = 8), so the η-row normalisation S(1) = 6 itself
fails; at 29, 71, 101 cells repeat as well (S(1) = 4). From 167 on the cells are distinct, units 2, S(1) = 6. For N = 2, 3, 4 the
comb sees n ∈ {2, 3}, where S(n) = 0 = 6a_η(n) and Λ_η = 0, so both combs are empty and W_row/6 − W_η = log(p/108)·A0 + Γ-shift:

| p | status | N | L | log(p/108) | W_η = Arch_108 eig (cosine) | W_row/6 min | W_row/6 − W_η eig |
|---|---|---|---|---|---|---|---|
| 251 | golden | 2 | 0.693 | 0.843 | 2.60 … 11.04 | 3.73 | 0.843 … 1.147 |
| 257 | control | 2 | 0.693 | 0.867 | 2.60 … 11.04 | 3.76 | 0.867 … 1.170 |
| 383 | golden | 3 | 1.099 | 1.266 | 1.68 … 10.11 | 3.39 | 1.266 … 1.733 |
| 389 | control | 3 | 1.099 | 1.281 | 1.68 … 10.11 | 3.41 | 1.281 … 1.748 |
| 461 | golden | 4 | 1.386 | 1.451 | 1.20 … 9.63 | 3.22 | 1.451 … 2.031 |
| 467 | control | 4 | 1.386 | 1.464 | 1.20 … 9.63 | 3.23 | 1.464 … 2.044 |
| 503 | control | 4 | 1.386 | 1.538 | 1.20 … 9.63 | 3.30 | 1.539 … 2.118 |

The difference is positive definite at every level, its smallest eigenvalue is log(p/108) (the conductor term) and the
spread above it is the Γ-shift; golden and control levels differ only through log p. No prime comb enters at these windows,
so these levels carry no information about Λ_row vs Λ_η.

## Verdict

* **Consistent:** (1) the Hecke pencil is exactly the generating function of the Eichler–Selberg elliptic weights, and its
  metric's positive range is the elliptic range; the trace formula checks 240/240. (2) the η row decomposes over essentially
  all weight-2 eigenforms with Σ w_f a_f(n) = 6a_η(n), Λ_row is linear in S and checks to 1e−11; W_row is PSD and dominates
  W_η.
* **Fails:** Tom's golden prediction ("golden primes will land on exactly the window, the others won't"): golden and
  control levels give the same residuals to the third digit, none near the noise floor (3′). (3) no nonnegative weight combination (pencil weights included) of the weight-k archimedean terms at one level
  reproduces k_108 on the spans (residual 0.08–0.23, wrong inertia); (4) W_row/6 does not approach W_η as p grows.
* **The archimedean term's source on the level side** is the weight-2, conductor-p factor Γ_ℂ(s + ½)p^{s}: kernel
  2 Re ψ(1 + iτ) + log(p/4π²), exceeding k_108 by log(p/108) (≈ the window length) plus 2 Re[ψ(1 + iτ) − ψ(½ + iτ)] > 0. Raising
  the weight at fixed level only raises it further (ψ(k/2 + iτ)). k_108 is the weight-1 kernel; on the level side it appears
  only as the k → 1 continuation of the weight family, which the pencil's generating function (p₁ = 0) and the trace
  formula do not contain.

## Scripts and runtimes (M5 Pro)

| script | output | wall |
|---|---|---|
| `es_identity.sage` | `es_identity.log` (no `.json`: stopped in the (167, 8) CuspForms cell after > 15 min) | (167, 6) cell 226 s |
| `es_check_k8_167.sage` | `es_check_k8_167.{json,log}` | 5 s |
| `brandt_decomp.sage 5003 6 full` | `brandt_decomp_5003.{npz,json,log}` | 3 min 13 s |
| `brandt_decomp.sage 20021 8` | `brandt_decomp_20021.{npz,json,log}` | 1 min 6 s |
| `weight_tower.sage` | `weight_tower.{json,log}` | 25 s |
| `row_weil.py` | `row_weil.{json,log}` | 2 s |
| `weight_tower.py` | `weight_tower_weil.{json,log}` | 8 s |
| `k1_extrapolation.py` | `k1_extrapolation.{json,log}` | 3 s |
| `golden_tower.sage 12` | `golden_tower.{json,log}` | 8 s |
| `golden_a2_all.sage`, `sqrt5_251.sage` | `.log` | 10 s each |
| `golden_tower.py` | `golden_tower_weil.{json,log}` | 14 s |
