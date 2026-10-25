# Radchenko–Viazovska 2019 — "Fourier interpolation on the real line"

*Read END TO END 2026-07-02 (24 pp., arXiv:1701.00265v2; Publ. Math. IHÉS 129
(2019) 51–81). PDF at `16_riemann_hypothesis/references/`. Notes for the
multiplicative-RV transposition (Ch16 tasks #2/#5); framework dictionary and
verbatim-vs-changes map at the end. No compression — this is the transfer copy.*

## 1. The statements

**Theorem 1 (even interpolation).** There exist even Schwartz functions
a_n: ℝ → ℝ such that for every even Schwartz f and every x ∈ ℝ:

    f(x) = Σ_{n≥0} a_n(x) f(√n) + Σ_{n≥0} â_n(x) f̂(√n),

absolutely convergent. (FT convention: f̂(ξ) = ∫f(x)e^{−2πixξ}dx.)

**Corollary 1 (uniqueness).** f(√n) = f̂(√n) = 0 for all n ≥ 0 ⟹ f ≡ 0.

**Theorem 2 (the ONE relation).** Ψ(f) = ((f(√n))_n, (f̂(√n))_n) is an
isomorphism of S_even onto ker L ⊂ s ⊕ s (s = rapidly decaying sequences),
where L((x),(y)) = Σ_{n∈ℤ} x_{n²} − Σ_{n∈ℤ} y_{n²}. **Poisson summation is the
unique linear relation on the interpolation data.** One functional, codim-1
image: one relation.

**Theorem 7 (odd interpolation).** For odd Schwartz f:
f(x) = d₀⁺(x)·(f′(0) + i f̂′(0))/2 + Σ c_n(x) f(√n)/√n − Σ ĉ_n(x) f̂(√n)/√n.
At x = 0 this reduces to **Guinand's formula** (Acta Math 101, 1959) with
r₃(m) = sum-of-three-squares counts:
f′(0) + Σ r₃(n)f(√n)/√n = i f̂′(0) + Σ r₃(n) i f̂(√n)/√n.

**Growth (Thm 4/6):** |b_n^ε(x)| = O(n²), |d_n^ε(x)| = O(n^{5/2}), uniform in
x — enough for tempered-distribution continuity; not optimal.

**Function space (§8, Prop 4):** the formula holds whenever f, f̂ decay like
(1+|x|)^{−13} (Carneiro's C²-interpolation trick); Question 1 (open): does it
hold whenever the RHS converges absolutely?

## 2. The construction

Basis via contour integrals of weakly holomorphic modular forms for the
**theta group Γ_θ = ⟨S, T²⟩** (index 3 in PSL₂(ℤ), cusps ∞ and 1, fundamental
domain |τ|>1, |Re τ|<1):

    b_m^ε(x) = ½ ∫_{−1}^{1} g_m^ε(z) e^{iπx²z} dz   (upper semicircle),
    a_n = (b_n^+ + b_n^−)/2,   â_n = (b_n^+ − b_n^−)/2.

- **Weight 3/2 data (even case):** g_n^ε(z+2) = g_n^ε(z),
  (−iz)^{−3/2} g_n^ε(−1/z) = ε g_n^ε(z); cusp conditions
  g_n^+ = q^{−n/2} + O(q^{1/2}), g_n^− = q^{−n/2} + O(1) at i∞; → 0 at cusp 1.
  Ansatz: **g_n^+ = θ³·P_n^+(J^{−1})**, **g_n^− = θ³(1−2λ)·P_n^−(J^{−1})**,
  P_n^± monic degree n (P_n^+ = Faber polynomials of 1/J). Examples:
  g₀⁺ = θ³; g₁⁺ = θ³(J^{−1}−30); g₂⁺ = θ³(J^{−2}−54J^{−1}+192);
  g₁⁻ = θ³(1−2λ)J^{−1}.
- **The Hauptmoduls:** λ = Θ₂⁴/Θ₃⁴ (Γ(2)); **J = λ(1−λ)/16 =
  Θ₂⁴Θ₄⁴/(16Θ₃⁸) = η(z/2)²⁴ η(2z)²⁴ η(z)^{−48}** (Γ_θ), J(−1/z) = J(z),
  J(z+2) = J(z), zero-free on ℍ, maps 𝒟 onto ℂ∖[1/64,∞); 1/J(1−1/z) =
  −4096q − 98304q² + … at the cusp 1. Jacobi: Θ₃⁴ = Θ₂⁴ + Θ₄⁴. Useful exact:
  (1−2λ)² = 1 − 64J; q^{1/2}dJ/d(q^{1/2}) = J′/(πi) = θ⁴(1−2λ)J.
- **Generating kernels (Thm 3):**
  Σ g_n^+(z) e^{iπnτ} = θ(τ)(1−2λ(τ))θ³(z)J(z) / (J(z)−J(τ)) =: K_+(τ,z);
  Σ_{n≥1} g_n^−(z)e^{iπnτ} = θ(τ)J(τ)θ³(z)(1−2λ(z)) / (J(z)−J(τ)) =: K_−(τ,z).
  K_ε has a **simple pole at z = τ with residue 1/(iπ)**; identities (21):
  K_ε(τ,−1/z) = ε(−iz)^{3/2}K_ε(τ,z); K_ε(−1/τ,z) = −ε(−iτ)^{1/2}K_ε(τ,z).
- **Odd case (§7):** weight 1/2, h_n^ε = θ·Q_n^±(J^{−1}) (×(1−2λ) for ε=−);
  d_m^ε = ½∫ h_m^ε(z)·x·e^{iπx²z}dz; generating functions are the SAME kernels
  with (τ,z) swapped: Σh_n^+(z)q^{n/2}_τ = −K_−(z,τ) — **even and odd bases are
  one kernel read in the two variables** ("a nice duality between the two").

**Interpolation basis properties (Prop 1/3):** b_m^ε even Schwartz, Fourier
eigenfunction b̂ = εb; **b_m^ε(√n) = δ_{n,m}** (n ≥ 1), b₀⁺(0) = 1,
b_m^+(0) = δ_{m,0}; **b_m^−(0) = −2 iff m ≥ 1 is a perfect square, else 0**
(this IS Poisson at x = 0 — the relation showing through the basis).
Odd: d_m^ε(√n) = δ_{n,m}√n, lim_{x→0} d_m^+(x)/x = δ_{m,0}.

## 3. The proof mechanics (what carries the load)

1. **The Gaussians are interpolated by construction.** F_ε(τ,x) :=
   ½∫K_ε(τ,z)e^{iπx²z}dz = Σ b_n^ε(x)e^{iπnτ} (25). Prop 2: F_ε continues
   analytically to all of ℍ and satisfies the **functional equation**
   F(τ,x) − F(τ+2,x) = 0 and
   **F(τ,x) + ε(−iτ)^{−1/2}F(−1/τ,x) = e^{iπτx²} + ε(−iτ)^{−1/2}e^{iπ(−1/τ)x²}**
   — i.e. equation (2) holds for every Gaussian e_τ(x) = e^{iπτx²} (36). The
   RHS is the **free Gaussian pair** — the deficiency of F from being modular
   invariant is exactly the function being interpolated plus its S-image.
2. **Cocycle bookkeeping (28–29):** φ_A := F_ε − F_ε|A is a Γ_θ-cocycle
   (Eichler cohomology shape); φ_{T²} = 0, φ_S = the free Gaussian pair. The
   whole hard part is bounding cocycle values by **walking the word**
   A = ST^{2n_m}⋯T^{2n_1}S: |ψ_A(τ′)| ≤ Σ_j |ψ_S(τ_j)|/|c_jτ′+d_j|^k.
3. **Lemma 2 (the descent):** τ_j = 2n_j − 1/τ_{j−1} (a continued-fraction /
   half-disk walk); Im(τ_j) strictly decreasing with **Im(τ_j) ≤ 1/(2j−1)** —
   the geometric engine (half-disk D′ = SD has diam(D′) ≤ diam(D)/(1+diam(D))).
4. **Hecke's lemma:** 2-periodic f with |f(τ)| ≤ C·Im(τ)^{−α} near ℝ has
   Fourier coefficients |a_n| ≤ C(eπ/α)^α n^α — converts the continuation
   bound into |b_n| = O(n²).
5. **Kernel estimates near the cusp 1 (33–35):** |θ(z)| ≪ |J(z)|^{−1/8}Im(z)^{−1/2},
   |1−2λ| ≪ |J|^{1/2}, |J(τ)−J(z)| ≫ √(|J(τ)|²+|J(z)|²) on the deformed
   contour ℓ (level line Re J = 1/64), |dz| ≪ |dt|/(|J|·Im(z)^{−2}).
6. **Density closes it:** (2) holds on span{e_τ}; compactly-supported
   f = F(x²)e^{−πx²} approximated by h_T = ∫_{−T}^{T} F̂(s)e_{i+2s}ds in every
   Schwartz seminorm ⟹ the tempered functional φ_x vanishes identically.
7. **Theorem 2:** image ⊂ ker L is Poisson; the inverse Φ((x),(y)) =
   Σx_na_n + Σy_nâ_n is well-defined by the growth bounds; the generating
   function of x^α d^β/dx^β b_n^ε satisfies the same cocycle machinery.

## 4. Specials worth keeping

- **d₀⁺(x) = sin(πx²)/sinh(πx)** — elementary closed form (via
  Σ(−1)ⁿ/(π(x²+n²)) = 1/(x sinh πx)); it and its FT vanish at ALL ±√n; every
  Schwartz function with that property is a multiple of it — **the
  one-dimensional annihilator/radical of the data map**. First considered by
  RAMANUJAN (Mess. Math 44, 1915, eq. 34 — he shows its Fourier invariance);
  directly related to the **Mordell integral** and Zwegers' mock theta thesis.
- **Laplace representation (§8):** shifting the contour,
  f(x) = sin(πx²)·∫₀^∞ g(1+it)e^{−πx²t}dt (for x² beyond the pole order) —
  the basis functions are **sin(πx²) × Laplace transforms of the modular form
  at cusp 1**; consequence: all but finitely many real zeros of b_m^± lie AT
  the nodes ±√n (the interpolation basis is "tight" — its zero set is the node
  set; Viazovska's double-zero mechanism is the packing instance of this).
- **Crystalline measures (§1 remark):** for each x, (2) defines a measure μ_x
  with locally finite support whose FT also has locally finite support — a
  crystalline measure in Meyer's sense. **The interpolation formula is a
  quasicrystal statement.**
- x = 0 of Theorem 1 IS Poisson (−a_{n²}(0) = â_{n²}(0) = 1 for n ≥ 1,
  a₀(0) = â₀(0) = 1/2, all other values 0): "(2) is a deformation of Poisson."
- Sphere-packing connection stated by the authors: the d=8/d=24 magic
  functions are "solutions to a very special case of an interpolation problem
  closely related to (2) that also involved values of the first derivative"
  (second-order interpolation at the packing nodes — the double zeros).

## 5. Framework dictionary (what is already ours)

| RV object | framework object (receipt) |
|---|---|
| Γ_θ, Θ₂/Θ₃/Θ₄, λ, the Θ₂↔Θ₄ S-swap | the magic function's b-side world; the −1 sector swap θ₂(−1/τ) = √(−iτ)θ₄ (65/73-E) |
| J = η(z/2)²⁴η(2z)²⁴/η⁴⁸ (the 24s) | the η-bridge; η²⁴ = Δ; 24 = dim Leech (53/60/66) |
| ε = ±1 Fourier eigen-split | the Krein (8⁺,7⁻) = W-parity = Fricke evenness (65/75); CKMRV's a/b split (60/64) |
| Poisson = the unique relation (Thm 2) | the one-ghost law: n_neg(A−P) = 1, paid by the pole (92/95/96/112 — now at 9 (mode,x) points incl. the pairs) |
| the free Gaussian pair in the cocycle | the mirror/method-of-images at the S-fixed point (91-B); the pole term as the form's one rank-one |
| d₀⁺ = sin(πx²)/sinh(πx), the 1-dim annihilator | the near-radical/E-map direction (74); the minimizer aligned with the pole leg |
| basis zeros AT the nodes (tightness) | zero-margin = double zeros (E₈ template entry); minimizer's Mellin zeros AT γ₁,γ₂ (76) |
| Laplace rep: sin(πx²)·L[g at cusp 1] | the E-map k = u^{1/2}Σh(nu) shape (74) — Mellin side |
| crystalline measures | the substrate quasicrystal (Ch4); Meyer cite shared |
| Guinand/r₃ identity (odd, x=0) | Guinand already in v1's explicit-formula lineage; r₃ = rank-3 shell counts |

## 6. The transposition map (feeds task #5)

**Verbatim under u = e^w / Mellin:**
- even Schwartz ↔ Fricke-even (u ↦ 1/u) test functions on ℝ₊;
- Gaussian e_τ ↔ theta-kernel family: the E-map of Gaussians is
  u^{1/2}θ(·)-type — the free term of the multiplicative cocycle is a THETA
  function and its S-image, with Poisson exact (the SvN intertwiner, C7);
- Fourier eigen-split ε ↔ Fricke parity (receipted identical);
- the kernel's simple pole at z = τ, residue 1/(iπ) ↔ the reproducing/
  evaluation structure any interpolation kernel needs;
- Hecke's lemma, contour estimates ↔ standard Mellin-side machinery.

**What genuinely changes (the content of the multiplicative statement):**
1. **The node sets are asymmetric.** RV: both sides sample at √n (norms of the
   rank-1 lattice ℤ). Multiplicative explicit formula: one side samples at
   log p^k with Λ(n)n^{−1/2} weights, the other at the zeros γ. The clean
   lattice-symmetric intermediate is the RANK-2 route: shells of ℤ[ω]/ℤ[i]
   on both sides of THEIR functional equation (110–113 — the pair forms).
2. **No Fuchsian group.** Γ_θ = ⟨S, T²⟩ is discrete; the multiplicative
   analogue ⟨Fricke, prime dilations⟩ is DENSE in the dilation group
   (log-primes ℚ-independent). The cocycle walk (Lemmas 2–3) has no literal
   analogue. Two resolutions, both already in the record: (a) the
   **Invariance Proposition** (proved) handles the dense subgroup exactly
   where RV walk their discrete words; (b) at a FINITE window x, the node set
   {log p^k ≤ L} is finite — **the window forms ARE the finite truncations of
   the multiplicative RV problem**, and the certified ladder is their data.
3. **The weight changes:** Gaussian self-dual e^{−πx²} ↔ the archimedean
   factor (Γ_ℝ for ζ; Γ_ℂ for the pairs) — Tate's local zeta at ∞; the
   Matsubara/digamma tower (91) is its shell expansion.
4. **What plays J:** open. Candidates from the record: the completed
   Ihara/Brandt local-factor family (the level tower as the Hauptmodul's
   Fourier ladder), or the η-quotient J itself carried through the exp/log
   dictionary (53/54's η S-transform = Wick = Cardy).

**The theorem to state (task #5, sharpened by this read):** an even-sector
reconstruction f ↦ {f at the multiplicative nodes; dual data} with **the
explicit formula as the unique linear relation** (the ker-L analogue), whose
interpolation basis is tight (zeros at the nodes — the zero-margin), whose
one-dimensional annihilator is the pole leg (the d₀⁺ analogue: note
sin/sinh — the same sinh denominators as the Matsubara tower), and whose
consequence via the kernel-checked rank-one/interlacing chain is W = ‖Tg‖².
T = the coefficient map of the basis.

## 7. Follow-ups (named)

- **Bondarenko–Radchenko–Seip, "Fourier interpolation with zeros of the
  Riemann zeta function"** — the direct ζ-nodes sequel; MUST be read before
  task #5 is finalized (it is the closest existing object to the
  multiplicative statement). Also Cohn–Kumar–Miller–Radchenko–Viazovska
  "universal optimality" (d = 8, 24; second-order interpolation) for the
  derivative-node variant, and Ramanujan 1915 / Mordell 1920 for d₀⁺.
- RV's Question 1 (function-space generality) is the same kind of domain
  question as the record's transport statement — noted, not load-bearing.
