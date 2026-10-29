# golden_cone — proposal (written before any computation of this experiment; 2026-10-29, written 11:43 EDT)

Tom: "it's to take that and solve." Three levers from the φ-spiral result (`compute/receipts/2026-10-29_phi_spiral/`):
(A) the light cone of the golden Weil element, (B) integrality of a_ℓ ∈ ℤ[φ] as arithmetic input, (C) Siegel / Maass sums
of squares (first registered as theory only; made a computed part by Tom's "put in 2 please", addendum §C below, written
before any computation). No computation of this experiment was run before this file (no timing probe).
Sage 10.9 (`sage -python`), `/usr/bin/python3` for tables. Scripts `compute/sage/golden_cone/` import
`compute/sage/brandt_sos/bs_core.py` (TestFn, arch_A, prime_powers, Level) and call `bs_brandt.py` unchanged by sys.path /
invocation; nothing is copy-edited. Time cap ~50 min from 11:39 EDT; any single computation > 5 min ⇒ shrink (stated in RUN.md).

## 0. Objects (registered; brandt_sos normalisation)
- Golden levels p ∈ {23, 67, 107, 167, 191, 199} (ε = +1 at 23, 67, 199; ε = −1, forced central zero, at 107, 167, 191).
  Brandt matrices B(n), n ≤ 100, from `bs_brandt.py p 100` (its convention checks rerun and kept). V = ker(B₂² + B₂ − I)
  (dim 2, the golden pair), T_ℓ|_V = a_ℓ·I + b_ℓ·T₂|_V with a_ℓ, b_ℓ ∈ ℤ (phi_spiral: ℓ ≤ 47; here every prime ℓ ≤ 97, ℓ ≠ p,
  integrality re-checked; a_ℓ also cross-checked against Sage `Newforms(p)` q-expansions).
- Test functions g = h * h̃, h ∈ {fejer, rcos, bump} (`bs_core.TestFn`, g(0) = 1, ĝ = |ĥ|² ≥ 0, g ≥ 0, non-increasing);
  supports X = e^{2a}: the brandt_sos GRID {1.5, 2, 3, 4, 6, 8, 12, 16, 24, 32, 50, 75, 100} for tables, a 120-point log scan
  of [1.2, 100] plus bisection for thresholds.
- A(g; N) = `bs_core.arch_A(T, N)` = log(N/4π²) + 2[−γ_E + ∫₀^∞ (1 − g)/(eˣ − 1) dx].
- P(g) = Σ_{ℓ^k ≤ X} log ℓ · g(k log ℓ) · M(ℓ, k), M(ℓ, k) = ℓ^{−k}[B(ℓ^k) − ℓB(ℓ^{k−2})] (`bs_core.Level.P`, ℓ ≠ p), and
  for ℓ = p ≤ X (only p = 23, 67) the term log p · g(k log p) · a_p^k p^{−k} with a_p = ε (B(p) = ε·I on V, phi_spiral;
  this is the a_N inclusion brandt_sos used at 11 / 37 in N2). 𝒲(g) = A(g; p)·I − 2P(g).
- **(A) decomposition:** 𝒲(g)|_V = α(g)·I + β(g)·T₂|_V (verified: least-squares residual of P|_V against span{I, T₂|_V}
  reported, pass if ≤ 1e−10 relative). With t ∈ {t₊, t₋} = {φ − 1 = 1/φ, −φ} the roots of x² + x − 1 (t₊ is the a₂ of the
  embedding φ ↦ φ, t₋ of φ ↦ −1/φ): W_± = α + β·t_±, i.e. w = α + β(φ − 1) = (α − β) + β·φ ∈ ℝ ⊗ ℚ(√5).
  Norm form N(w) = W₊W₋ = α² + αβ(t₊ + t₋) + β² t₊t₋ = **α² − αβ − β²** (= x² + xy − y² under (x, y) = (α, −β); indefinite,
  discriminant 5). Trace Tr(w) = W₊ + W₋ = 2α − β. Totally positive ⟺ N(w) > 0 and Tr(w) > 0 ⟺ w in the future cone.
  Normalisation check: W_± against Σ_γ ĝ(γ) over PARI zeros of the golden newform at 23 (and one twisted level, 107, if
  `lfunmf` runs < 2 min), rcos, X ∈ {8, 20, 50}; pass if relative error ≤ 1e−4.
- **(B) prime-side function.** For λ = a_ℓ (|a_ℓ| ≤ 2√ℓ, Satake α'β' = 1, α' + β' = λ/√ℓ, α'^k + β'^k = 2T_k(λ/2√ℓ)):
  p_ℓ(λ) = log ℓ · Σ_{k ≥ 1, ℓ^k ≤ X} g(k log ℓ) ℓ^{−k/2} · 2T_k(λ/2√ℓ)  (checked against the eigenvalue of M(ℓ, k) on V:
  ℓ^{−k}[a(ℓ^k) − ℓ a(ℓ^{k−2})] = ℓ^{−k/2}(U_k − U_{k−2})(x) = 2ℓ^{−k/2}T_k(x)). For ℓ | N (N prime ≤ X):
  p_N(±1) = log N Σ_k g(k log N)(±1)^k N^{−k}, max over the two signs — the same in box and lattice bounds.
  S_box(g) = Σ_ℓ max_{λ ∈ [−2√ℓ, 2√ℓ]} p_ℓ(λ) (dense grid of 20001 points + endpoints + Chebyshev critical points refined);
  S_R(g) = Σ_ℓ max_{λ ∈ L_ℓ(R)} p_ℓ(σ₁λ), L_ℓ(R) = {x + yω ∈ R : |σ₁|, |σ₂| ≤ 2√ℓ} for R ∈ {ℤ[φ], ℤ[√2], ℤ[√3], ℤ}
  (enumerated exactly; Galois-stable, so the max over σ₁ covers both embeddings; for ℤ the integers in the box).
  W_box(g; N) = A(g; N) − 2S_box, W_R(g; N) = A(g; N) − 2S_R: lower bounds for W_f(g) uniform over every weight-2 newform of
  conductor N (box) / every one with all a_ℓ ∈ R (lattice), assuming only Deligne (|σ(a_ℓ)| ≤ 2√ℓ). Since L_ℓ(R) ⊂ box,
  S_R ≤ S_box, and ℤ ⊂ every R so S_ℤ ≤ S_R.
  X_box(g, N), X_R(g, N) = the first support (scan + bisection to 0.1 % in X) at which the bound becomes negative.
  N ∈ {23, 67, 107, 167, 191, 199} and N ∈ {10³, 10⁴, 10⁶, 10⁹} (conductor term only: no ℓ | N term).
  Conductor-free measure: Δ_R(g, X) = 2(S_box − S_R) (the log-conductor the integrality saves) and N_box(X)/N_R(X) = e^{Δ_R},
  N_·(X) = the least conductor at which the bound is ≥ 0 at support X. Per-prime gain 2(max_box p_ℓ − max_R p_ℓ) at X = X_box.

## 1. Predictions with thresholds (registered)
- (A) N(w) > 0 and Tr(w) > 0 (w totally positive) at every level, every g, every X ≤ 100 (GRH for these forms is numerically
  known; the check is also a normalisation check). Geometry, my predictions: δ(X) := min(W₊, W₋)/A decreases with X at every
  level (approach to the boundary, as brandt_sos's min W_f → 5e−4 at 101); the boundary is approached by the embedding with the
  larger |a_ℓ| pattern, not always the same one across levels. At ε = −1 levels the zero side contains ĝ(0) (the forced zero at
  s = ½, multiplicity 1, so min(W₊, W₋) ≥ ĝ(0) under GRH): prediction min(W₊, W₋)/ĝ(0) ≥ 1 at every X there, and
  W − ĝ(0) behaves like the untwisted W (the offset is the whole difference). Thresholds: "approaches the boundary" = δ < 0.05
  at some X ≤ 100; "fixed offset visible" = at every ε = −1 level, every g, min W/ĝ(0) ∈ [1, 1.5] at X ≥ 16.
  Prediction: approach at untwisted levels (δ < 0.05) and not at twisted levels (held off by ĝ(0) ≈ (∫h)², which grows like a).
- (B) POS = X_R/X_box ≥ 1.5 for R = ℤ[φ] at some N; NEG = X_ℤ[φ]/X_box < 1.1 at every N and g. **Prediction: NEG** for ℤ[φ]
  (L_ℓ(ℤ[φ]) has covolume √5 in ℝ², so already at ℓ = 2 its largest element φ² = 2.618 is close to 2√2 = 2.828; the gain
  sits at ℓ ∈ {2, 3, 5} and is ≲ 0.3 in log-conductor units). Ordering of gains predicted: ℤ > ℤ[√3] > ℤ[√2] > ℤ[φ]
  (sparser lattice, larger gain; ℤ[φ] has the smallest discriminant), i.e. "golden closes" in the sense of giving MORE
  positivity is predicted false; X_ℤ/X_box ∈ [1.1, 1.5]. X_box ≥ X_D (brandt_sos's Deligne range) by construction.
- (C) recorded as theory in RESULTS (Siegel 1945, Maass 1941; the transcendence gap) — superseded by §C below.

## 2. Controls (registered)
(B)(i) R = ℤ[√2], ℤ[√3] (same construction); (B)(ii) R = ℤ (rational forms, e.g. elliptic curves). (A): untwisted vs twisted
levels; a g not of positive type is not used (not needed: positivity there is not expected).

## §C. Addendum (2026-10-29, 11:43 EDT, Tom: "put in 2 please"; written before any computation, run after (A) and (B))
- (C1) For each golden level, g ∈ {fejer, rcos, bump}, X ∈ GRID: w = (α − β) + β·φ; w_d = (a + bφ)/d, d = 10^k, k ∈ {2, 4, 6},
  a = round(d(α − β)), b = round(dβ). Report whether w_d is totally positive whenever w is, and every break (expected only where
  min(W±) ≲ (1 + φ)/d, i.e. near the boundary).
- (C2) d = 10^k with k even is a square (10^{k/2})², so w_d = Σ (x_i/10^{k/2})² ⟺ n := a + bφ = Σ x_i², x_i ∈ ℤ[φ]. Search:
  x₁ from the lattice points with σ_j(x₁)² < σ_j(n) ordered by N(n − x₁²) ascending (up to 4000 tries), x₂ over all lattice
  points with σ_j(x₂)² ≤ σ_j(m), m = n − x₁², and test whether m − x₂² is a square in ℤ[φ] (exactly, integer arithmetic). If
  three squares fail within the bound, try four and say so. Record x_i (as u + vφ) and the number of candidates tested.
  Maass: every totally positive n ∈ ℤ[φ] is a sum of three squares, so a failure is a search limit, not a counterexample.
  Since x = u + vφ acts on the golden pair as (u + v)·I + v·T₂ (T₂|_V = φ − 1), each decomposition gives
  𝒲(g)|_V = Σ_i ((u_i + v_i)I + v_i T₂)² / d + E, |E| ≤ (1 + φ)/(2d) per embedding (rounding).
- (C3) Uniformity: (a) the embedding ratio ρ(X) = W₊/W₋ — "the same squares up to scaling" across X requires ρ constant;
  reported per level (range over X, and whether it varies by > 1 % over every doubling of X); (b) whether any x_i is shared
  between adjacent supports (exact decompositions at k = 4, 6); (c) a fixed finite set of squares S with nonnegative rational
  coefficients covers w(X) iff the ray of w lies in the cone of S; reported: the X-range covered at each level by the squares of
  the units {1, φ^{±1}} (cone of ratios [φ^{−4}, φ^{4}] = [0.146, 6.85]) and the least n with {φ^{±2n}} covering all X ≤ 100.
- (C4) Controls ℤ[√2], ℤ[√3]: w' = α + β·√D (embeddings α ± β√D; total positivity reported, it is not implied by (A)),
  w'_d = (round(dα) + round(dβ)√D)/d, same search for 3, then 4, then 5 squares in ℤ[√D]. Note registered before computing:
  (u + v√D)² = u² + Dv² + 2uv√D, so a + b√D with b odd is never a sum of integral squares (the Siegel obstruction at 2).
  Prediction: decomposition fails for 40–60 % of the totally positive w'_d in each control ring (b odd ⇒ fail), 0 % in ℤ[φ].
- Part C POS / NEG (registered): POS = (C1) no breaks except within (1 + φ)/d of the boundary AND (C2) every totally positive
  w_d decomposes into ≤ 3 squares in ℤ[φ] AND (C4) failure ≥ 30 % in both control rings AND (C3) one fixed set of squares
  "up to scaling" (ρ constant within 1 %) over some X-range of ratio ≥ 2 at some level. NEG = (C3) fails everywhere (ρ varies
  by > 1 % on every doubling at every level; no x_i shared between adjacent X at k ≥ 4). MIXED = C1/C2/C4 as Siegel/Maass
  predict, C3 NEG. **Prediction: MIXED.** Meaning registered in advance: C1, C2, C4 are theorems about ℤ[φ] applied to a
  rounding of w; the decomposition denominators 10^{k/2} are unbounded as k grows because w is transcendental, so the sums of
  squares are approximate identities with error ~ 1/d, not an exact certificate.
