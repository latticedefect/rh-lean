# Bondarenko–Radchenko–Seip — "Fourier interpolation with zeros of zeta and L-functions"

*Read END TO END 2026-07-02 (51 pp., arXiv:2005.02996v3). PDF at
`16_riemann_hypothesis/references/`. The ζ-nodes sequel to RV 2019; the transfer copy
for the Ch16 program. Companion notes: `radchenko_viazovska_2019.md`.*

## 1. The main theorems

**Theorem 1.1 (ζ-nodes interpolation).** There exist rapidly decaying even entire
U_n(z) (n ≥ 1) and V_{ρ,j}(z) (ρ nontrivial zeros of ζ, 0 ≤ j < m(ρ)) such that for
every even f ∈ H₁ (analytic in |Im z| < ½+ε, sup_{|y|<½+ε}∫|f(x+iy)|(1+|x|)dx < ∞)
and every z in the strip:

    f(z) = Σ_{n≥1} f̂(log n/4π)·U_n(z)
         + lim_k Σ_{0<γ≤T_k} Σ_{j<m(ρ)} f^{(j)}((ρ−½)/i)·V_{ρ,j}(z),

with interpolatory duality (1.3): U_n vanishes at all zero-nodes to full multiplicity,
Û_n(log n′/4π) = δ_{n,n′}; V_{ρ,j} dual at zero-nodes, V̂_{ρ,j}(log n/4π) = 0.
UNCONDITIONAL (no RH; zero-nodes (ρ−½)/i may be complex — f analytic in the strip).

**Corollary 1.1 — THE UNIQUENESS THEOREM (the death-by-uniqueness clause, proved):**
(i) even f ∈ H₁ with f̂(log n/4π) = 0 ∀n ≥ 1 AND f^{(j)}((ρ−½)/i) = 0 at all zeros
⟹ f ≡ 0. (ii) f divisible by ζ(½+is) is determined by the prime-side data alone.
Sensitivity: both break if ANY single node is removed — exactly-determined, no slack.

**§4.4 — the Riemann–Weil functional W on the basis (the bridge to our W):**
    W·U_n = π⁻¹ Λ(n)/√n  if n is a SQUARE, else 0;
    W·V_{ρ,0} = 2;   W·V_{ρ,j} = 0 (j > 0).
The mirror's +2 (receipts 91-E/92) is W's value on every zero-node basis function; the
prime side survives only at squares (93's blind b₄/b₉ ≈ 1/12 square-detection). BRS
close §4.4 with the open invitation: "worthwhile searching for further relations
between our Fourier interpolation formula and the Riemann–Weil explicit formula."

## 2. The machinery

- **Kernels:** D(w,s) = Σβ_n(s)n^{−w/2} (Dirichlet series from modular-integral
  coefficients); H(w,s) = ζ(s)/ζ(w)·D(w,s) with H(1−w,s) = −H(w,s), H(w,1−s) = H(w,s);
  poles at w = s, 1−s (residues 1, ∓1) and at w = ρ (order ≤ m(ρ)). Contour integral
  (1.7)/(4.13) computed two ways (Dirichlet series vs residues) = the interpolation.
- **Modular integrals (§3):** F_k^ε(τ,s) = unique 2-periodic moderate-growth solution
  of F(τ) − ε(τ/i)^{−k}F(−1/τ) = (τ/i)^{−s} − ε(τ/i)^{s−k} — the free term is the
  MELLIN pair (s ↔ k−s built in); F_k^±(τ,k−s) = ∓F_k^±(τ,s) (3.14). Kernels
  K_k^±(τ,z) = θ^{2k}(τ)θ^{4−2k}(z)·(J-ratio)/(J(τ)−J(z)) (3.7), residue (πi)⁻¹ at
  z = τ. J = 16/(λ(1−λ)) = (θ/η)¹²·(…) — Hauptmodul; g_{n,k}^± ∈ M!_{2−k}(Γ_θ, ∓).
- **Coefficients:** α_{n,k}^±(s) = ½∫g_{n,k}^±(z)(z/i)^{−s}dz — entire, exponential
  type ≤ π/4 (Fourier transform of C^∞ function supported in [−¼, ¼]) (3.15).
  A_k^±(w,s) = π^{−w}Γ(w)Σα_{n,k}^±(s)n^{−w}; functional equations
  A(k−w,s) = ±A(w,s), A(w,k−s) = ∓A(w,s) (4.2). Bochner's converse theorem ⟹ these
  are essentially UNIVERSAL for Dirichlet series with this FE — a strengthening of
  Knopp's abundance principle.
- **h_n^±(s) = (ζ*(s)/2)Σ_{d²|n}μ(d)α^±_{n/d²,1/2}(s/2)** (4.7) — Möbius over square
  divisors; U_n^±(z) = h_n^∓(½+iz); V via Laurent coefficients of H at ρ (4.10).
- **Analysis:** Lemma 4.3 (Ramachandra–Sankaranarayanan): |ζ|⁻¹ ≤ exp(c(loglog T)²) on
  good heights T_k ∈ [2^k, 2^{k+1}] — how the zero-side limit is taken. §6: the
  cocycle-walk estimates via I(τ) (invariant height) and N(τ) (inversion count of the
  canonical word); ∫N(x+iy)dx = (2/π²)log²y + O(log y), computed through
  ζ²_odd(s+1)/ζ_odd(2s+2) (6.9→Ψ(s)); the constant c₂ = (12 + 4log2 − 24logπ −
  288ζ′(−1))/(3π²) = 1.180066…
- α-sum bounds: Σ_{n≤x}|α^±_{n,k}(s)|² ≪ x^{k+|k−1|}log²x (Prop 6.4); partial sums
  Σ_{n≤x}α = ±α₀(πx)^k/Γ(k+1) + (πx)^s/Γ(s+1) + O(x^{k/2}log³x) (Prop 6.5) — the
  square-root/marginal growth family (cf. A(y) = −b₀⁻(0)y^{1/2} + O(y^{1/4}log³y),
  (7.7) — the same √-marginality as the η-norm on the line, receipt 85).

## 3. The family (§5) — our objects are inside

- **§5.3.1: Dedekind zetas of imaginary quadratic fields**: H± = ζ*_K(s)/ζ*_K(w)·A₁^±;
  nodes Λ* = {±log(2n√N)/(2π)}, N = |Δ_K| — **the rank-2 route's pairs
  ζ·L(χ₋₃), ζ·L(χ₋₄) have their interpolation bases here** (products of even×odd
  character L-functions covered explicitly). **Hecke newform L-functions** via A_k^±,
  k ≥ 2, nodes {±log(2n√N)/(2π)} — the cuspidal/Brandt tower side.
- §5.1/5.2: even/odd Dirichlet characters (Γ_ℝ vs Γ_ℂ((s+1)/2)); odd case special
  points carry −Σr₃(n)n^{−(w+1)/2} (the r₃ shells — Guinand/118 again).
- §5.3.2: kernels WITHOUT Euler products exist but lose the basis property and need
  worse growth (Jensen/Borel–Carathéodory replaces Lemma 4.3) — **the Euler product is
  what buys the good basis** (the h = 1 tether, again).
- §5.3.3: arithmetic progressions may be adjoined (r^{ns/2}P(r^{−(s−1/2)})) — the
  node set is deformable in controlled ways.

## 4. Density and the uncertainty principle (§2.4, §5.3.4)

Kulikov's bound (via Karnik–Romberg–Davenport prolate eigenvalue estimates — the
Landau–Pollak/Slepian machinery): N_Λ(T) + N_{Λ*}(W) ≥ 4WT − Clog^{2+η}(4WT) for any
interpolation pair. For the ζ basis this is saturated MARGINALLY — equality up to logs
— and saturation IS the Riemann–von Mangoldt formula N(T) = (T/2π)log(T/2πe) + O(logT).
Same for every member of the §5 family. **Published form of: the node density sits AT
the uncertainty bound (the one-cell law, 98) and the counting formula is its expression
(115-R).** The √n case satisfies it with room (T² + W² ≥ 2WT); the ζ case with none.

## 5. What this changes for the program (the deltas)

1. **The death-by-uniqueness clause of the assembled close is now a CITATION**
   (Corollary 1.1), not an RV-analogy: an even H₁ function with zero data on
   {prime side} ∪ {zero side} vanishes. What remains of the clause is MEMBERSHIP:
   the limit annihilator lies in H₁ and has zero data — the domain checklist in its
   final coordinates.
2. **The W-on-basis values (§4.4) diagonalize our functional**: W = 2·Σ_ρ(evaluation)
   + (squares-only comb) in BRS coordinates — the swing's structure (M − Z(N) ⪰ 0,
   residual N⁻²) is the finite section of this.
3. **One machinery for the whole family** — ζ, the pairs, Dirichlet L, Hecke newforms:
   the γ₁-swap invariance (112) is the measured shadow of §5's uniform construction.
4. **Zero margin = marginal density saturation** — Kulikov + Riemann–von Mangoldt;
   Rodgers–Tao's "barely true" is the interpolation-density statement.
5. Their §4.4 closing question (relations between the interpolation basis and the
   Riemann–Weil formula) is precisely the program's live edge; the certified window
   forms + the assembly certificate are data toward it.

## 6. Honest deltas the paper does NOT give

- No positivity statement anywhere: BRS reconstruct; they do not sign. The Stability
  Lemma (W ≥ 0 on the positive-type cone) is untouched by their theorems — it gains
  its uniqueness clause and its coordinates, not its proof.
- H₁ is an analyticity class (strip), not L² — the membership clause for our limit
  objects is a real (finite, classical) verification, same shape as the old transport
  checklist.
- The zero-side limit is conditional (lim over good T_k, Lemma 4.3) — order of
  summation matters off RH; any use must respect their T_k structure.
