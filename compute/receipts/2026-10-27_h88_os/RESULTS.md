VERDICT: NEG

**H88 test (a) on Q^(X): NEG, and the reason is structural.** With θ = W (w ↦ −w), the truncated form Q^(2.5) is **not**
reflection-positive on any one-sided span tested: 6 levels (5003, 20021, 50021; class levels 1013, 1091, 1571), two span
families, 2–4 supports each, 34 (level, support, span) cases, and every one is indefinite (n₊ ≥ 1 and n₋ ≥ 1, all
eigenvalues resolved against the half-row and float tolerances). It is not reflection-positive **by construction** either.
Taken term by term, only the Γ-shift (and on the ζ route the pole/photon term) is a positive crossing kernel. The
archimedean term is a **negative** crossing kernel. Each prime-power term and the dual remainder is **indefinite**,
whatever its sign. The limit Q_η is not reflection-positive either: on (log 46)/2 it has inertia (7, 0, 9) on the
one-sided cosine span, and the level forms converge to it there. Positivity under reflection is preserved in the limit
(the cone is closed), so no reflection-positive finite form, a "Wilson action" or anything else, can converge to Q_η on
that span. The registered predictions (i) and (ii) held; the brief's expectation for (ii) was wrong in the direction
registered in proposal.md. The controls separate. Addendum part (iv): the Hecke-eigenbasis sum of squares FAILS. All
417 per-eigenform pieces at 5003 are indefinite in both W sectors and every orbit; their weighted sum does not
reproduce Q^OS (it misses the composite-n and dual terms). The mass-gap term is itself indefinite (part (iv)(d), NEG).

## What was run (proposal.md, derivation.md before any computation)
- **The form.** Q^OS(g) := Q(θg, g) for real g supported in (0, a), θg(w) = g(−w). Q here is the symmetric bilinear form of
  Q^(X), with X = 2.5. Exactly (derivation.md §3), Q^OS(g) = ∫∫ g(x)g(u) κ_e(x + u) dx du is a **Hankel** form in the even
  part κ_e of the explicit-formula kernel on (0, 2a). Weil positivity is the **Toeplitz** form ∫∫ g(x)g(u) κ(u − x).
  Engine: on the augmented list [g, θg], C_ij = W(L_i ∗ L_j) is computed with link5's and positive_chase's machinery
  (imported unchanged). t-terms use θ-permuted correlations; I_X uses the FFT contour of `pcore.py`. Then
  Q^OS = (C[:M,:M] + C[M:,M:])/2. OS₊ = C[:M,:M] sees κ on t > 0 (the S side); OS₋ sees t < 0 (the dual side).
- **Spans** on (0, a), bump b = S(w/δ)S((a − w)/δ), δ = min(a/4, ¼). `oscos` is b·cos(πkw/a), k < 16. `ossites` is six
  Gaussian "sites" centred at a(j + ½)/6 with width a/10. `ossites` replaced the registered `osmix`, whose
  1, e^{±w/2}, w − a/2 are nearly dependent on short intervals: in the 5003 a = (log 46)/8 test, kept in data/test_*, a
  rank-one term showed ±1e−7 noise.
- **Supports**: a = (log 46)/8, /4, /2 and the level's own (log N)/2 at 5003, 20021 and 50021 (at 5003 own = (log 46)/2);
  own (log N)/4 and (log N)/2 at 1013, 1091, 1571. These are the supports where positive_chase found Q^(2.5) positive
  definite.
- **Rows**: positive_chase's, read in place (sha256 in RUN.md): 5003 to 410000, 20021 to 150000, 50021 to 600000, the
  class levels to 200000. Each eigenvalue was also computed with the dual row cut at half length; tolerance as in
  pG_sweep, scaled by the span's Gram condition.

## (i) The OS form (full table: tables.md T1)
| level | p mod 108 | support (a) | Q^(2.5)_OS oscos: inertia, λ_min / λ_max | ossites | Q_η^OS oscos | Q_η^OS ossites |
|---|---|---|---|---|---|---|
| 5003 | 35 | (log 46)/8 (0.479) | (7, 0, 9), −1.232 / 0.228 | (2, 0, 4) | (0, 6, 10), max 1.5e−15 | (0, 0, 6) |
| 5003 | 35 | (log 46)/4 (0.957) | (7, 0, 9), −1.249 / 0.446 | (1, 0, 5) | (0, 6, 10) | (0, 0, 6) |
| 5003 | 35 | (log 46)/2 = own L/2 (1.914) | (7, 0, 9), −2.038 / 1.734 | (2, 0, 4) | (7, 0, 9), −2.13 / 2.14 | (2, 0, 4) |
| 20021 | 41 | (log 46)/8 | (7, 0, 9), −1.259 / 0.291 | (2, 0, 4) | (0, 6, 10) | (0, 0, 6) |
| 20021 | 41 | (log 46)/4 | (6, 0, 10), −1.242 / 0.745 | (2, 0, 4) | (0, 6, 10) | (0, 0, 6) |
| 20021 | 41 | (log 46)/2 | (7, 0, 9), −2.112 / 1.981 | (2, 0, 4) | (7, 0, 9) | (2, 0, 4) |
| 20021 | 41 | own L/2 (2.610) | (7, 0, 9), −3.624 / 3.260 | (3, 0, 3) | (7, 0, 9), −3.73 / 3.28 | (3, 0, 3) |
| 50021 | 17 | (log 46)/8 | (7, 0, 9), −1.255 / 0.381 | (2, 0, 4) | (0, 6, 10) | (0, 0, 6) |
| 50021 | 17 | (log 46)/4 | (6, 0, 10), −1.241 / 0.170 | (2, 0, 4) | (0, 6, 10) | (0, 0, 6) |
| 50021 | 17 | (log 46)/2 | (7, 0, 9), −2.129 / 2.137 | (2, 0, 4) | (7, 0, 9) | (2, 0, 4) |
| 50021 | 17 | own L/2 (3.069) | (8, 0, 8), −4.219 / 4.077 | (3, 0, 3) | (8, 0, 8), −4.22 / 4.07 | (3, 0, 3) |
| 1013 | 41 | own L/4 (0.549) | (8, 0, 8), −1.330 / 0.387 | (3, 0, 3) | (0, 6, 10) | (0, 0, 6) |
| 1013 | 41 | own L/2 (1.099) | (7, 0, 9), −1.664 / 1.695 | (3, 0, 3) | (4, 0, 12) | (1, 0, 5) |
| 1091 | 11 | own L/4 (0.576) | (8, 0, 8), −1.231 / 0.392 | (3, 0, 3) | (0, 6, 10) | (0, 0, 6) |
| 1091 | 11 | own L/2 (1.151) | (8, 0, 8), −1.880 / 1.820 | (2, 0, 4) | (4, 0, 12) | (1, 0, 5) |
| 1571 | 59 | own L/4 (0.660) | (7, 0, 9), −1.221 / 0.621 | (3, 0, 3) | (0, 6, 10) | (0, 0, 6) |
| 1571 | 59 | own L/2 (1.320) | (7, 0, 9), −1.562 / 1.655 | (3, 0, 3) | (5, 0, 11) | (2, 0, 4) |

The span is one-sided, so it is not the even span whose Weil block positive_chase measured. In every case the
half-row λ_min equals λ_min to the printed digits.
**Instrument check (Toeplitz side):** the Weil block B(g_k, g_l) of the same one-sided functions is **positive definite in
all 34 cases**. λ_min runs from 3.54 (a = 0.48) down to 0.026 (50021, own L/2). This is positive_chase's positivity seen
through the same machinery. Q_η's form is θ-invariant to 7.8e−15. The same functions and the same form give a positive
Weil block and an indefinite OS block.

**Registered (i): held.** Q^OS is indefinite everywhere, with a majority of negative squares at short supports. On oscos at
a ≥ (log 46)/4, n₊ ≥ 2 and n₋ ≥ 2 in every case: n₊ = 6–8, n₋ = 8–10.

## (ii) Termwise: is Q^(2.5)(θg, g) a sum of crossing kernels c·F(θ·)F(·), c ≥ 0? (tables.md T2, T3)
| term (as it enters Q^(X)) | crossing-kernel type (derivation §4; measured) | OS inertia, oscos, 5003 at (log 46)/2 | size (max abs λ) |
|---|---|---|---|
| local: log(p/108), −log N₁, the arch constant (all ∝ δ(t)) | one-sided: exactly 0 on one-sided supports | (0, 16, 0) | 0 (exactly) |
| archimedean, kernel −K(\|t\|), K = Σ_k e^{−(k+½)t} | **negative** crossing kernel, −Σ_k (∫g e^{−(k+½)x})² | (0, 5, 11) at every level and support (ossites (0, 0, 6)) | 1.26–1.31 |
| Γ-shift Γcorr, kernel ½e^{−\|t\|/2} | **positive** crossing kernel, rank 1 | (1, 15, 0) everywhere | 0.17 (a = 0.48) … 0.39 (1.91) |
| S-comb −c_S(n) n^{−½} δ(t − log n), each n | **indefinite** (the involution u ↦ log n − x): λ_min = −λ_max for c_S(n) < 0 (n = 7, 13, 19) and > 0 (n = 25, 31) alike; OS₊ only (OS₋ (0, 16, 0)) | n = 7: (8, 0, 8), ±0.368; n = 25 (c > 0): (4, 7, 5), ±0.32 | 0.03–0.6 per term; total 1.08 |
| dual remainder −I_X (D at t = −log(n/N₁), minus the removed zeros) | **indefinite**: OS₋ = the D comb; OS₊ ≠ 0 = the removed far-left zeros (complex exponents e^{(s−½)t}, each of inertia (1, 1)) | (8, 0, 8); OS₊ (5, 6, 5), OS₋ (8, 0, 8) | 0.96 (0.23 at a = 0.48) |
| photon/pole (ζ route only), kernel e^{t/2} + e^{−t/2} | **positive** crossing kernel, rank 2 | (2, 14, 0) | — |

**Registered (ii): held**, and the brief's expectation is corrected as registered. The sign of a prime term does not matter
for reflection positivity: a δ at t > 0 is an involution and indefinite either way. The archimedean term is itself
reflection-negative, so the record's "the archimedean term dominates" makes things worse. The only reflection-positive
terms are rank 1 (Γcorr) and rank 2 (the pole).
**What breaks it:** below the first prime power with Λ_η ≠ 0 (log 7 = 1.95 > 2a), Q_η^OS is the archimedean term alone
and is **negative semidefinite by construction** (λ_max ≤ 1.5e−15). The level's Q^(2.5) adds the dual remainder there,
which brings 6–8 positive squares (λ_max 0.06–0.74). Above log 7 the comb terms make both forms indefinite with balanced
inertia.

## (iii) Controls (tables.md T4): the instrument separates
- Positive (reflection-positive kernels): the free-field kernels e^{−|t|/2} and e^{−|t|} give (1, 15, 0) at every level and
  support. The flipped archimedean +K gives (11, 5, 0) on oscos and (6, 0, 0) on ossites. None has a resolved negative
  eigenvalue.
- Negative: the Gaussian kernel e^{−t²/2σ²} with σ = a/2 has a positive definite Toeplitz block, (10, 6, 0) on oscos with 6
  below tolerance, but an indefinite Hankel block, (5, 7, 4) at 5003: positive definite is not the same as
  reflection-positive on these spans. A single shift δ(t − a) gives (8, 0, 8) with λ_min = −λ_max, an involution.
- Decisive control: Q_η is indefinite at (log 46)/2 (7, 0, 9) and at own L/2 at 20021 (7, 0, 9) and 50021 (8, 0, 8).

## (iv) Photon route (tables.md T5; `os_photon.py`)
Only the limit object Λ_* = Y^s Γ(s) L_*(s), L_* = ζ L(χ₋₃)(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}), with poles at s = 0, 1,
was tested.
- Pole plus archimedean has **exactly one positive square** on every span and support: (1, 6, 9) on oscos, (1, 0, 5) on
  ossites. This is by construction: e^{t/2} + e^{−t/2} − Σ_k e^{−(k+½)t} = e^{t/2} − Σ_{k≥1} e^{−(k+½)t} is one positive
  crossing plus a negative semidefinite part. On a = (log 46)/8, below every prime power of L_* (the first, 2, has
  log 2 = 0.69 < 0.957 = 2a, but its −L′/L coefficient is 0), Q_*^OS has inertia (1, 6, 9): the photon is the single
  positive reflected direction.
- From a = (log 46)/4 the comb makes Q_*^OS balanced and indefinite: (6, 0, 10), (8, 0, 8), (9, 0, 7), (8, 0, 8) on oscos.
  The Weil block is positive definite throughout (λ_min 4.2 … 1.7).
- **The finite photon levels Ξ_p (5003 / 20021 / 50021) were not computed.** Λ_R = Nr^{−s/2}Λ_lev/6 − Nr^{1−s}Λ_*(s − 1) is
  not an Euler product. front_law's code evaluates Ξ_p on the line and does not give its explicit-formula prime side,
  and building one (a contour log-derivative of Λ_R) was not attempted in the time. Q_*^OS is indefinite from
  a = (log 46)/4, so the closedness argument below applies to the photon route as well, on those spans.

## Addendum part (iv): sum of squares in the joint Hecke eigenbasis (registered in proposal.md at 20:39 EDT, before computing; os_hecke ran 20:40–20:42)

VERDICT (iv): NEG

The hypothesis was that the reflection form is a weighted sum of squares over the Hecke eigenforms, Q^OS = Σ_f w_f |A_f|²,
with the Gross–Waldspurger weights w_f = |⟨f, P_η⟩|² ≥ 0. It FAILS at 5003, as registered, in three independent ways.
- **(0) A priori.** Part (i) measured Q^(2.5)_OS indefinite at 5003 on every span. A weighted sum of squares with w_f ≥ 0 is
  PSD, so no functionals A_f can give such a representation.
- **(a) Every per-eigenform piece is indefinite.** The piece Q_f is the Weil form of L(f, s) (weight 2, centre ½):
  archimedean kernel −e^{−|t|}/(1 − e^{−|t|}), prime powers q^k < e^{2a} with coefficient (α^k + β^k) log q / q^{k/2},
  where α + β = λ_f(q)/√q.
  - Source data: exp_hecke_generator's cache `level_5003.npz` (sha256 708203f1…), with B_q for q ≤ 43 and H = 418, read in
    place. The joint eigenbasis is numerical, as in ss_eigen.py (off-diagonal 1e−10).
  - Weights: Σ w_η = 6.000 and w_η(Eis) = 1e−29. The row's linear identity checks: S(q)/S(1) equals the w-average of
    λ_f(q) at every q ≤ 43 (e.g. −1.0000 at 7 and 13).
  - Result: all **417 of 417 cusp forms** give indefinite pieces Q_f^OS, on both spans, at a = (log 46)/8, /4 and /2.
    None is PSD and none is negative semidefinite. At a = (log 46)/8, 2a = 0.957 > log 2, so a_f(2) ≠ 0 already acts.

| support | span | Q_f^OS λ_min over f | λ_max over f | n₊ over f | indefinite: W = +1 / W = −1 | by orbit: cubic(3) / 194 / 220 |
|---|---|---|---|---|---|---|
| (log 46)/8 | oscos | −1.46 … −1.04 | 0.0056 … 0.98 | 5–6 | 223 / 194 | 3 / 194 / 220 |
| (log 46)/8 | ossites | −1.31 … −0.85 | 0.0050 … 0.92 | 1–2 | 223 / 194 | 3 / 194 / 220 |
| (log 46)/4 | oscos | −2.78 … −0.86 | 0.65 … 2.34 | 6–9 | 223 / 194 | 3 / 194 / 220 |
| (log 46)/4 | ossites | −2.59 … −0.61 | 0.52 … 2.11 | 2–4 | 223 / 194 | 3 / 194 / 220 |
| (log 46)/2 | oscos | −5.07 … −1.76 | 1.76 … 5.00 | 7–9 | 223 / 194 | 3 / 194 / 220 |
| (log 46)/2 | ossites | −4.78 … −0.83 | 0.97 … 4.62 | 2–4 | 223 / 194 | 3 / 194 / 220 |

- **(c) The W sector does not matter.** The mean λ_min is −1.16 for W = +1 and −1.14 for W = −1 (oscos, (log 46)/8), and
  −3.16 against −3.02 at (log 46)/2. As derived, ε_f does not enter Weil's form of L(f), and the conjugation
  W·P_η = ζ₃P̄_η acts on the vector, not on the per-f form.
- **(b) Σ_f w_f Q_f^OS does not reproduce Q^OS.** Write avg = Σ_f w_f Q_f^OS / Σ_f w_f. Distances are max |λ| of the
  difference, compared with the t-term part arch108 + Γcorr − comb_S of Q^(2.5)_OS:
  - (log 46)/8: 0.020 of 1.11, all of it the arch mismatch (Γ(s + ½) for f against arch108 + Γcorr for the level).
  - (log 46)/4: 0.38 of 1.00. Of this, 0.35 is the comb: the averaged prime-power terms, e.g. the average of
    a_f(2)² − 2 at n = 4, are nonzero where the level's comb_S is 0.
  - (log 46)/2: 0.99 of 1.16, with the comb at 0.97 of 1.08.

  The level's dual term −I_X (OS norm 0.23 / 0.96 at (log 46)/8 and /2, os_5003.json) has **no counterpart** in Σ_f w_f Q_f.
  It carries the far-left and band zeros of Λ_S, and no L(f) has those. The explicit formula is linear in −L′/L, and
  Λ_S = Σ_f w_f Λ_f is a sum of L-functions, not a product. Only the first-order prime terms agree (checked to 3.5e−15).
- **Sum of indefinite pieces.** avg has inertia (0, 6, 10) at (log 46)/8, i.e. negative semidefinite, while every piece is
  indefinite. At larger supports avg is (6, 0, 10) and (8, 0, 8). Wherever the sum has a sign, it comes from cancellation
  among indefinite pieces: the Davenport–Heilbronn situation in the coordinator's FAIL reading.
- **Photon row P₀.** With the weights w⁰_f = |⟨f, P₀⟩|² (cusp part; Σ w⁰ = 6, of which the Eisenstein part is 0.043), avg⁰
  has inertia (5, 0, 11), (6, 0, 10), (8, 0, 8) on oscos. The pole is a **positive** OS square (part (iv) on the ζ route),
  not a negative one, so "Σ w|A|² − |pole|²" does not match the sign structure.

### (iv)(d) Mass gap ("the indefinite non golden have the mass gap")

VERDICT (iv)(d): NEG

- **How the gap enters (derived before computing).** The ℓ-term of Q_f^OS is −(λ_f(ℓ) log ℓ/ℓ) J_ℓ, with J_ℓ the OS block of
  δ(t ∓ log ℓ), an involution with eigenvalues ±1. Write λ_f(ℓ) = (ℓ + 1) − h_f(ℓ), with h_f(ℓ) ∈ [(√ℓ − 1)², (√ℓ + 1)²]
  (ham_cusp_bounds). The gap term is then Σ_ℓ h_f(ℓ)(log ℓ/ℓ) J_ℓ, a sum of positive multiples of involutions.
- **Measured.** The gap term is **indefinite for all 417 cusp forms** at every support and span; none is PSD. Its
  eigenvalues straddle 0 symmetrically in size: λ_min −2.01 … −0.06 and λ_max 0.06 … 2.01 at (log 46)/8 on oscos;
  −11.1 … −6.8 against +13.5 … +20.6 at (log 46)/2. It is not a positive mass that could absorb the negative parts.
- **Trend.** The negative parts of the pieces grow with support (λ_min ranges −1.46…−1.04, −2.78…−0.86, −5.07…−1.76 on
  oscos), so they do not shrink relative to the gap.
- **"Golden."** At 167 (N = 1) the window is trivial and Q^(X) is not computable, so the golden pair (ℚ(√5)) could not be
  tested. At 5003 the classification is by W sector and T₂-orbit degree (3, 194, 220): every class is indefinite in
  every case. Whether the degree-194 / 220 fields contain ℚ(√5) was not decided.
- 20021 was not done: there is no Hecke cache (`level_20021.npz`) in the scratchpad, and building one with Sage
  (H ≈ 1670) did not fit the extension.

## Convergence of the OS block (post hoc, not registered; tables.md T6, `os_diff.py`)
‖OS(Q^(2.5) − Q_η)‖ at a = (log 46)/2:
- oscos: 1.217 → 0.484 → 0.259.
- ossites: 0.177 → 0.017 → 0.0011, from 5003 to 20021 to 50021.

So Q^(2.5)'s OS block converges to Q_η's there, as its Weil block does (0.69 → 0.09 → 0.19 oscos, 0.089 → 0.0035 →
0.0003 ossites). At a = (log 46)/8 on oscos neither block converges over this range: OS 0.23 → 0.30 → 0.38, Weil
0.47 → 0.56 → 0.81. Frequencies there reach about 98, beyond the front 0.116√p ≈ 8–26. ossites behaves better: OS 0.13 →
0.23 → 0.06, Weil 0.38 → 0.03 → 0.04. This is a property of the high-frequency span, not of the reflection.

## What this says about H88
1. **No "Wilson action" exists in the literal OS sense with θ = W, for a structural reason, not a numerical one.**
   - Weil's form is a Toeplitz form in its kernel. Reflection positivity with θ = W asks for a Hankel form to be positive,
     and a translation-invariant kernel passes that test on (0, ∞) exactly when it is a positive Laplace transform
     (Bernstein–Widder, quoted from memory).
   - On the zero side, every zero on the line contributes 2cos γ(x + u), which has one positive and one negative square.
     A zero would contribute a positive square only if it were real.
   - On the prime side, every prime-power term is an involution (indefinite), and the archimedean term is negative.
   - So the OS form of Weil's functional is indefinite as soon as the span sees a prime power, and on shorter spans it is
     reflection-**negative**: Q_η by construction, Q^(X) up to the dual remainder's positive squares.
   - The lattice OS mechanism (S₊ + θS₊ + Σ c θF·F, c ≥ 0) has nothing to act on, because the explicit formula's crossing
     terms are not of that form.
2. **The closedness argument rules out any reflection-positive approximant of Q_η.** The forms with Q(θg, g) ≥ 0 on V form
   a closed cone, and Q_η^OS has resolved negative and positive squares at a = (log 46)/2 (λ = −2.13, +2.14). So a
   sequence of finite forms that is reflection-positive with θ = W cannot converge to Q_η on V ∪ θV, whatever its
   construction. Q^(2.5)'s own OS block does converge to Q_η's there, indefinite.
3. **What survives of the analogy (my reading, not tested beyond this run).**
   - Weil positivity sits on the Minkowski (Wightman) side, not the Euclidean side.
   - The "Euclidean Weil distribution" Σ_γ e^{−γ|τ|} would be reflection-positive exactly under RH, but its prime side
     needs Dirichlet series off the real log axis, so there is no termwise construction (derivation.md §5).
   - On short supports there is a by-construction sign. Q_η is reflection-**negative** below log 7, and with θ′ = −θ
     (reflection with a sign) it is reflection-positive there.
   - The photon route has exactly one positive OS square below its first prime power. This echoes the pencil's
     one-negative-square inertia (H − 1, 0, 1), with the sign reversed, and is noticed, not tested.
   - None of this reaches the supports where RH content lives.
4. **H89 / item 14's missing half** (positivity of Q^(X) by construction) cannot come from reflection positivity with W.
   Positivity there remains positivity by observation.

## Lean statements this suggests (not written, not nodes; Tom's call)
- (a) `hankel_shift_indefinite`: for c > 0 and real g supported in (0, c), ∫ g(x) g(c − x) dx takes both signs. The map is
  an involution with eigenvalues ±1. So no prime-power term of an explicit formula is reflection-positive or
  reflection-negative.
- (b) `arch_reflection_negative`: for real g supported in (0, ∞) with suitable decay,
  ∫∫ g(x) g(u) e^{−(x+u)/2}/(1 − e^{−(x+u)}) dx du = Σ_k (∫ g e^{−(k+½)x})² ≥ 0. With the record's sign, Q_η(θg, g) ≤ 0 for
  g supported in (0, a) when 2a < log 7. This is Mathlib-provable: a geometric series and Fubini.
- (c) `rp_cone_closed`, the closedness corollary: if Q_p → Q on V ⊕ θV and Q(θg₀, g₀) < 0, then Q_p(θg₀, g₀) < 0 for
  large p. Instantiating it needs a certified negative direction of Q_η^OS at a = (log 46)/2: interval arithmetic on
  16 × 16 entries, not done here.

## Departures and errors
- The registered `osmix` span was replaced by `ossites` after the first 5003 test (see above). The osmix test values are
  kept in data/test_os_5003_f8_osmix.*: Q^OS (1, 0, 5), Q_η^OS (0, 0, 6).
- derivation.md §1 writes the archimedean kernel as "−2K(|t|)". The two-sided kernel is −K(|t|), and Γcorr's is
  ½e^{−|t|/2}: the engine's 2∫₀ then means both sides. No sign or inertia statement changes; the corrected kernels are in
  the table above.
- `os_diff.py` and its convergence table were not registered.
- The class levels finished first (their rows are shorter), so the step-3 commits run in the order class levels, then
  5003 + 20021, then 50021, not 5003 first.

## Not done
- **Ξ_p at finite p** (see (iv)).
- **The Davenport–Heilbronn control**: not needed once the Gaussian control separated positive definite from
  reflection-positive.
- **Certified (interval) eigenvalues.**
- **X ≠ 2.5.** The termwise argument does not depend on X.
- **Supports beyond (log N)/2.**
- **Lean**: nothing written or built.
- **Part (iv) at 20021, and the golden pair at 167** (see part (iv)).
