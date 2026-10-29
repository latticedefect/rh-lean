# brandt_sos — proposal (written before any computation of this experiment; 2026-10-29, written 10:52 EDT)

Tom: "go for it" — does the Weil (explicit-formula) positivity at a Brandt level admit a certificate of the Dirichlet-form
type that proves the YMClosure lemma `deligne_eichler_shifted_posDef` (ForMathlib/.../BrandtShiftedPosDef.lean:
xᵀG(rI − B)x = ½ Σ_ij d_i B_ij (x_i − x_j)²)? No computation was run before this file (not even a timing probe).
Python: `sage -python` (Sage 10.9). Scripts in `compute/sage/brandt_sos/`, outputs in this folder.

## 0. Objects (registered)
- Level p prime; Sage `BrandtModule(p)` (maximal order of the quaternion algebra ramified at {p, ∞}), class number H,
  weights w_i (`monodromy_weights`), d_i = 1/w_i, Brandt matrices B(n) (`hecke_matrix(n)`). Checked and reported per level:
  integer entries ≥ 0; row sums (or column sums — the convention is reported and B transposed if needed) = σ₁(n) for
  (n,p) = 1; d-reversibility d_i B_ij = d_j B_ji; the Hecke recursion B(ℓ^{k+1}) = B(ℓ)B(ℓ^k) − ℓB(ℓ^{k−1}) on the
  directly computed B(4), B(8), B(9), B(25).
- Test functions: g = h * h̃, h even real supported in [−a, a], normalised ∫h² = 1 (so g(0) = 1, ĝ = |ĥ|² ≥ 0).
  h ∈ {fejer: (1 − |x|/a)₊, rcos: cos²(πx/2a)·1_{|x|≤a}, bump: exp(−1/(1 − (x/a)²))}. Supports X := e^{2a} ∈
  {1.5, 2, 3, 4, 6, 8, 12, 16, 24, 32, 50, 75, 100}; thresholds located by bisection in a.
- P(g) = Σ_{ℓ≠p, k≥1, ℓ^k ≤ X} log ℓ · g(k log ℓ) · ℓ^{−k} · [B(ℓ^k) − ℓB(ℓ^{k−2})] (B(ℓ^{−1}) = 0, B(1) = I).
  On a newform f: eigenvalue = Σ log ℓ g(k log ℓ) ℓ^{−k/2}(α'^k + β'^k) (α'β' = 1, α' + β' = a_ℓ/√ℓ); on the constant
  vector: r(g) = Σ log ℓ g(k log ℓ)(1 + ℓ^{−k}) (since σ(ℓ^k) − ℓσ(ℓ^{k−2}) = 1 + ℓ^k).
- **ℓ = p**: for p ∈ {101, 167, 389, 1009} and X ≤ 100 < p the term ℓ = p never occurs (support of g). It is included,
  via a_p of the newform (Λ_f(p^k) = (a_p/√p)^k log p), only in the level-11 / 37 normalisation checks. Documented.
- Weil explicit formula for L(f, s), Λ(s) = (√p/2π)^s Γ(s + ½) L(f, s) (analytic normalisation, root number ±1):
  Σ_γ ĝ(γ) = A(g) − 2·P_f(g), A(g) = g(0) log(p/4π²) + 2[−γ_E g(0) + ∫₀^∞ (g(0) − g(x))/(eˣ − 1) dx]
  (from Re ψ(1 + ir) = −γ_E + Σ_n (1/n − n/(n² + r²)) and FT of e^{−n|x|}). 𝒲(g) = A(g)·I − 2P(g); W_f = A − 2P_f.
- **Normalisation checks (pass / fail recorded, gate for trusting everything else):** (N1) Brandt cusp eigenvalues of
  B(ℓ) at p = 11, 37, 101 equal a_ℓ of the newforms (Sage `Newforms` / elliptic curves) for ℓ ≤ 50; (N2) Σ_γ ĝ(γ) over
  PARI `lfunzeros` of 11a and 37a (T = 120, γ = 0 counted with multiplicity) against A − 2P_f, h = rcos, X ∈ {8, 20, 50}:
  pass if agreement to 1e−4 relative (tail of ĝ ~ r^{−6} beyond T); (N3) at every level, min_f W_f ≥ 0 for every
  positive-type g (it is Σ_γ ĝ(γ) with ĝ ≥ 0 and the zeros real — GRH for these forms is numerically known).

## 1. A derivation registered before computing (it decides part (ii))
A_m := B(ℓ^m) − B(ℓ^{m−2}) (A_0 = I, A_1 = B(ℓ)) counts the primitive (cyclic) ideals of norm ℓ^m, so A_m ≥ 0 entrywise,
and B(ℓ^k) = Σ_{j≥0} A_{k−2j}. Then B(ℓ^k) − ℓB(ℓ^{k−2}) = A_k − (ℓ − 1)Σ_{j≥1} A_{k−2j}, and regrouping by A_m,
  P(g) = Σ_ℓ log ℓ Σ_m c_m(ℓ) A_m,  c_m(ℓ) = ℓ^{−m}[ g(m log ℓ) − (ℓ − 1) Σ_{j≥1} ℓ^{−2j} g((m + 2j) log ℓ) ].
If g ≥ 0 and g is non-increasing on [0, ∞) then c_m ≥ ℓ^{−m} g(m log ℓ)·ℓ/(ℓ + 1) ≥ 0, so **every off-diagonal entry of
P(g) is ≥ 0** (the diagonal is irrelevant to the identity). For h ≥ 0 even and unimodal (all three h above), g = h * h̃ is
≥ 0 and unimodal, so I predict: off-diagonal positivity holds at **every** support for fejer / rcos / bump; it can fail only
for g with sign changes or non-monotone g. Post-registration extra family to probe (ii) at all: h_osc = rcos·(1 − κ x²/a²)
with κ = 3 (h changes sign, g has negative values), reported separately.

## 2. The certificate and why (iii) is tautological apart from the bound
With P d-reversible, row sums r, off-diagonals ≥ 0: xᵀG𝒲x = (A − 2r) Σ d_i x_i² + Σ_{i<j} 2 d_i P_ij (x_i − x_j)²
(= (A − 2r)‖x‖²_G + 2E(x), E(x) = xᵀG(rI − P)x; on a cusp eigenvector E = (r − P_f)‖f‖², giving A − 2P_f — the constant
is checked numerically to 1e−10 on random x). Hence, with λ₁ = cusp spectral gap of the Laplacian G(rI − P) (w.r.t. G):
**needed gap (2r − A)/2 ≤ λ₁ ⟺ max_f P_f ≤ A/2 ⟺ 𝒲 ⪰ 0 on the cusp space.** The certificate is an exact restatement;
its content is entirely in an independent lower bound for λ₁. Bounds compared: (T) trivial λ₁ ≥ 0 (the YMClosure argument,
ρ(P) ≤ r); (C) Cheeger λ₁ ≥ h_G²/(2D), h_G = min_{d(S) ≤ d(V)/2} Σ_{i∈S, j∉S} d_i P_ij / d(S), D = max_i Σ_{j≠i} P_ij —
exact h_G by enumeration where H ≤ 20 (101, 167), else the sweep-cut value (an UPPER bound for h_G, so the reported Cheeger
number there is optimistic, not rigorous); (D) the Deligne/Ramanujan comparator, not combinatorial: |P_f| ≤ 2Σ log ℓ
|g(k log ℓ)| ℓ^{−k/2} (Eichler–Shimura–Deligne), positivity while A ≥ 4Σ log ℓ |g| ℓ^{−k/2}.

## 3. Predictions with thresholds (registered)
- (i) A − 2r: positive for small support (prime sum empty or nearly), negative beyond a threshold X_free(p, h) that grows
  with log p (A ~ log(p/4π²), r ~ Σ Λ(n) g(log n) ~ X/log X): predicted X_free ∈ [3, 12] for these p. So beyond X_free a
  GAP is needed; 2r − A grows like X/log X.
- (ii) Off-diagonals of P(g) ≥ 0 at every X for fejer / rcos / bump (derivation §1). Negative entries appear for h_osc once
  the sign change of g is inside [0, log X].
- (iii) Needed gap (2r − A)/2 vs actual λ₁ = r − max P_f vs Cheeger: λ₁ ≥ needed at every X (N3); Cheeger ≤ r/8-ish while the
  needed gap → r(1 − A/2r) → r, so Cheeger certifies only in a thin band X_free < X ≤ X_Ch with X_Ch/X_free ≤ 1.5; the trivial
  bound certifies exactly X ≤ X_free.
- (iv) The certificate is "free" (T suffices) exactly for X ≤ X_free, which is **beyond** the empty-prime-sum range (X < 2)
  but **inside** the Deligne range X_D (the certificate's free condition uses the Hecke-trivial bound |P_f| ≤ r, weight
  ~ Λ(n) against Deligne's 2Λ(n)/√n): predicted X_free < X_Ch < X_D at every level, every h.
- POS (registered meaning): a Dirichlet-form certificate with a combinatorial (non-Deligne) gap bound proves 𝒲 ⪰ 0 on the
  cusp space for X beyond the Deligne range X_D — i.e. it gives something positivity-wise not already known — or at least
  with X_Ch/X_free growing with p. NEG: off-diagonal positivity fails as soon as the prime sum is nonempty, OR the needed
  gap exceeds every combinatorial bound beyond X_Ch with X_Ch < X_D (the certificate only reproduces the Hecke-trivial range).
  MIXED: structure holds (§1 confirmed: identity, nonnegativity, reversibility at every support) but the gap does not.
  **Prediction: MIXED** — (ii) POS for unimodal g, (i) A − 2r < 0 beyond X_free ≈ 3–12, (iii)/(iv) NEG (X_Ch < X_D;
  the certificate beats the empty-prime-sum range but not the Deligne range). Meaning: the YM-type identity transfers
  exactly, but at large support it is equivalent to a near-Ramanujan spectral gap of the weighted Brandt graph, which no
  combinatorial expansion bound supplies; the certificate is a reformulation, not a source of positivity.

## 4. Controls (registered)
- (a) Random d-reversible nonnegative family, same support pattern and row sums: S = G·offdiag(P) symmetric, S'_ij = S_ij·u_ij
  (u_ij = u_ji ~ U[0.5, 1.5], numpy seed 20261029, 20 draws), P'_ij = S'_ij/d_i (i ≠ j), P'_ii = r − Σ_{j≠i} P'_ij. Identity
  holds by construction (checked); prediction: its "cusp" spectrum is not square-root-cancelled, so A − 2λ_max(P'|cusp) < 0
  at supports where the arithmetic 𝒲 is still ⪰ 0 (the random matrix has the identity but no arithmetic gap). Reported:
  the first X where some draw is indefinite vs the arithmetic min W_f there.
- (b) g not of positive type: g_bad(x) = (1 − (x/2a)²)₊ (ĝ_bad(r) = 4(sin cr − cr cos cr)/(c²r³), c = 2a, changes sign;
  g_bad ≥ 0 and decreasing, so off-diagonals stay ≥ 0 and the identity holds). The certificate is exact, so it must never
  certify where 𝒲(g_bad) is indefinite on the cusp space: soundness check (fail = a bug). Also report whether 𝒲(g_bad) is
  ever indefinite on the cusp space (N3 does not apply to it).

## 5. Levels, sizes, time
p = 101, 167, 389, 1009 (5003 only if B(n), n ≤ 100, takes < 3 min). Time cap 45 min wall clock from 10:47 EDT; any single
computation > 5 min ⇒ shrink (fewer n or drop the level), said in RUN.md. Brandt matrices cached in data/ (.npz gitignored,
sha256 in RUN.md). Post-hoc additions labelled.
