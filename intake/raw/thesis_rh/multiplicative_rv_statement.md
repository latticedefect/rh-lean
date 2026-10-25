# The one open statement, in interpolation coordinates

*2026-07-02. Task: state the remaining theorem precisely (formerly "the multiplicative
RV statement"). Written after reading RV 2019 and BRS 2020 END TO END (notes in
`Refs/notes/`). The statement below is the Stability Lemma of
`stability_lemma_close.md`, transcribed into the coordinates where its uniqueness
clause is a published theorem. Tiers inline.*

## 1. The coordinates (all cite)

BRS 2020, unconditional: even f ∈ H₁ (analytic in |Im z| < ½+ε, mild integrability)
decomposes as

    f = Σ_{n≥1} f̂(log n/4π)·U_n + lim_k Σ_{γ≤T_k} Σ_j f^{(j)}((ρ−½)/i)·V_{ρ,j}

with the duality (1.3), the uniqueness Corollary 1.1 (zero data ⟹ f ≡ 0, sensitive to
every single node), and the Riemann–Weil functional's values on the basis (§4.4):

    W·U_n = π⁻¹Λ(n)n^{−1/2}·[n square],   W·V_{ρ,0} = 2,   W·V_{ρ,j>0} = 0.

The same machinery covers the pairs ζ·L(χ₋₃), ζ·L(χ₋₄) (§5.3.1, Dedekind zetas of
imaginary quadratic fields) and Hecke newform L-functions — the whole family the
certified instruments measured (receipts 112/113/119).

## 2. The statement

**THE STABILITY LEMMA (interpolation form).** Let 𝒞 ⊂ H₁ be the positive-type cone:
h = g ⋆ g̃ with g even, compactly supported (equivalently ĥ = |ĝ|² ≥ 0). Then

    W(h) ≥ 0 for every h ∈ 𝒞.

By the Stability Theorem (Lean: `vacuum_stability_implies_rh`; Weil 1952 + parity +
density) this implies RH. In BRS coordinates W(h) expands over the basis values above:
the zero-side coefficients of h enter with weight 2 each (the mirror's charge — the
+2 measured to 1e-25 in receipt 91-E), the prime side survives only at squares. On RH
the zero-nodes are real and W(h) = Σ 2·ĥ-mass at the nodes ≥ 0 is manifest; the Lemma
is the assertion WITHOUT that assumption.

## 3. What is now cite, and what is open

**Cite (new tonight):**
- The interpolation basis and its duality — BRS Thm 1.1. *[proved, unconditional]*
- **The uniqueness/death clause** — BRS Cor 1.1: even H₁ data-annihilators vanish.
  The assembled close's "the remainder dies by uniqueness" is this citation, provided
  the membership clause below. *[proved]*
- The density criticality — Kulikov + the Riemann–von Mangoldt saturation (§2.4,
  §5.3.4): the node system has NO slack; zero margin is the density statement.
  *[proved; the one-cell law (98) and the counting formula (115-R) are its measured
  shadows]*
- The family uniformity — §5: one construction for ζ, the pairs, Dirichlet L, Hecke
  newforms. *[proved; the γ₁-swap (112) is its measured shadow]*

**Open — the two clauses that remain (the honest residue, final coordinates):**
- **(M) Membership.** The finite-window near-annihilators (the certified minimizers,
  contained in the theta/E-map sector at 0.9999+, receipts 116/117) converge as
  x → ∞ to an object IN H₁ with vanishing data — at which point Cor 1.1 kills it and
  the margin's death is forced. Finite, classical verification (analyticity in the
  strip + the integrability condition); the same shape the transport checklist always
  had, now in the class where the uniqueness theorem lives.
- **(P) Positivity on the cone.** W(h) ≥ 0 for h ∈ 𝒞 — the ∀g statement itself.
  BRS reconstruct but do not sign; no published theorem signs it (it is RH). The
  assembly (`stability_lemma_close.md`) is its architecture: modular norm [receipted]
  + one-relation confinement [RV Thm 2 + kernel-checked interlacing] + the mirror's
  payment of the one direction [exact] + (M). Under (M), the confinement and payment
  clauses reduce (P) to the certified-and-dying finite margins — the write-up of that
  reduction is the paper's closing section.

## 4. The falsifiable edge

Everything in §3-cite is checkable against our receipts: the W-basis values against
91-E/92 (+2 exact, squares-only comb — 93's blind b₄/b₉ ≈ 1/12 was the square
detection); the density criticality against 98/115-R; the family uniformity against
112/113/119. Any mismatch between the BRS structure and a certified receipt would
break the coordinates — none exists as of receipt 119 (26/26).
