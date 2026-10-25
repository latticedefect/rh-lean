# Reference note: arXiv:2607.00096v1 — Bateman & Turok, "Escape from Ostrogradsky via Hidden Ghost Parity"

*Sam Bateman, Neil Turok (Edinburgh; Turok also Perimeter). hep-th, 30 Jun 2026. 6 pp. (Letter + 3 appendices).
Pulled from arXiv 2026-08-30 02:51 into the inbox (was cited in Ch4 §4.5.6 pt 4 and in `2608.12210_READ.md`
but not held). Read 2026-08-30 in full from the text layer (`2607.00096v1.txt`).*

## What the paper does

A counterexample to Ostrogradsky-as-usually-applied-to-QFT: the perfect-square theory
`S = −½∫(□φ + λ(∂φ)²)²` is quantized covariantly on a **Krein space** and shown to have positive
transition probabilities at tree level, to all orders in perturbative causality/unitarity (optical theorem).

- **Spectral condition kept**, Hilbert space dropped. Free field `□²φ = 0`, propagator `−i/(p²+iε)²`,
  commutator `Δ(x) = −(1/8π)ε(x⁰)θ(x²)`, Wightman `W̃(p) = θ(p⁰)δ₁'(p²)` — the derivative of a delta is
  indefinite, so the inner product is indefinite. Coherent states `|f⟩ = e^{−iφ(f)}|0⟩` give
  `⟨f|Ĥ|f⟩ = E(Δf)`, unbounded below — consistent with positive spectrum only on a Krein space (App. A).
- **Krein structure.** `K = K₊ ⊕ K₋`, operator `κ` with `κK± = ±K±`, `κ² = 1` — **they call κ "ghost
  parity"** (terminology from Holdom 2408.04089). It induces the positive norm `⟨·|κ|·⟩`; no preferred
  choice, all such norms equivalent. "κ is merely a useful tool for proving positivity."
- **Generalized Born rule** `Prob(A) = tr(A†A) = tr(S†P_out S P_in)` (eq. 6). Additivity: linearity of
  trace. Conservation: pseudo-unitarity `S†S = 1`. Positivity: holds if `A` is **weakly ghost symmetric**,
  `A = B + C` with `B = κBκ` and `C` null and orthogonal to `B`; then `Prob(A) = tr(B†κBκ) ≥ 0` (eq. 8).
- **Cross section** derived from the Born rule with off-shell states differentiated w.r.t. external masses
  before going on-shell: `dσ/dΩ = 3λ⁴/(32π²s)`, matching Holdom. "Only on-shell probabilities, not
  amplitudes, are physically meaningful" in higher-derivative QFT.
- **Classical ghost symmetry (§IV).** `Ω = λ⁻¹e^{λφ}`, action `−(1/2λ²)∫(□Ω/Ω)²`; introduce `Υ`,
  `S₁,₁ = ∫(∂Ω∂Υ + ½λ²Ω²Υ²)` — the **O(1,1) model**; integrating out `Υ = □Ω/(λΩ)²` recovers PS with
  measure `DΩ/Ω ∝ Dφ`. Symmetry `O(1,1) ≅ SO⁺(1,1) ⋊ K₄`: the connected scale transformation
  `(Ω,Υ) ↦ (e^σΩ, e^{−σ}Υ)` **is the shift symmetry** of PS; one of the discrete `Z₂`'s, **charge
  conjugation `(Ω,Υ) ↦ (Υ,Ω)`, is ghost parity.** In `(Ω,Υ) = (T+X, T−X)`, `T` has positive and `X`
  negative kinetic term; `κ: X ↦ −X`. On `φ`: `φ ↦ −φ + λ⁻¹ ln(□φ + λ(∂φ)²)` (eq. 15), an on-shell
  involution.
- **Quantum ghost symmetry (§V).** Operator-algebra homomorphism `R` (eq. 16), `R†H₁,₁R = H_φ` up to a
  boundary term; `S_φ = R∞† S_ΩΥ R_{−∞}` (eq. 17) — a **Bogoliubov transformation** (App. C, a
  negatively-charged squeezing operator `Q_t`). Every covariant projection in the `φ` theory maps to a
  charge-neutral (ghost-even) projection plus negatively-charged operators that are null and orthogonal
  (eq. 19–21) ⟹ weak ghost symmetry ⟹ `Prob > 0`.

## Outlook (their list, verbatim in substance)

1. PS = conformally flat limit of quadratic gravity; **diffeo Ward identity guarantees renormalization
   preserves the PS form**; graviton, its ghost and a vector mode decouple; dS/AdS backgrounds allowed;
   PS's long-wavelength instability "is just the familiar blowup of the cosmological scale factor in de
   Sitter"; dS stable when zero modes handled.
2. PS is the simplest of a large class with hidden ghost parity: **N-component four-derivative scalar on
   `ℝ × S^{N−1}` embedding in an `O(N,N)` two-derivative model — large-N solvable**; gauged versions —
   "results will be presented elsewhere."
3. **Lattice**: positive Euclidean action; initial investigations (with P. Morandes) show **a mass gap
   generated like QCD** and `⟨(∂φ)²⟩ ≠ 0` at strong coupling — offered as a route to the gauge-gravity
   hierarchy.
4. Cosmology: "the key to obtaining consistent probabilities is a discrete hidden ghost parity, **not
   shift symmetry**"; shift-non-invariant terms are allowed by ghost parity (relevant to 2302.00344).

Refs that matter here: [17] Bateman–Turok, unitarity/positivity from hidden ghost parity, to appear;
[19] Holdom 2408.04089 "Making sense of ghosts" (source of the term); [23] = 2608.12210; [25] the CFQG
paper, to appear; [27] Romatschke 2603.19877 negative-coupling φ⁴ phase diagram.

## What this settles for the thesis (read against §4.5.6 pt 4, §11.2.5, §12.1.5)

- **Their κ is our `J = sign(S)`** — literally: `κK± = ±K±`, `κ² = 1`, the operator that is `+1` on
  positive-norm and `−1` on negative-norm states. The framework's `J = sign(S)` on `Π₇` with inertia
  `(8,7)` is exactly this object, and `[U(t), J] = 0` is their "S is ghost-symmetric" (strong form, not
  just weak). *That identification is correct and is a real, finite instance of their structure.*
- **Their κ is not CPT and not the horizon.** It is charge conjugation `Ω ↔ Υ` inside the `O(1,1)` host —
  an internal `Z₂`. Nothing in the paper links it to the black mirror, to time reversal, or to gravity
  (beyond PS = CFQG). So "κ is the CPT mirror / the Atkin–Lehner `W`" is the **framework's** claim, and it
  is identification-grade at best.
- **The thesis conflates two operators.** §4.5.6 pt 4 says both "`κ = sign(B₂(167))`" (correct) and
  "Turok's hidden ghost parity κ on the golden pair is the Galois conjugation `√5 → −√5` swapping
  `1/φ ↔ −φ`." These are different: `sign(B)` is **diagonal** on the orbit-a eigenvectors (`+1` on
  `v_{1/φ}`, `−1` on `v_{−φ}`); the Galois map **swaps** them (and is semilinear — it acts on the
  coefficient field, not as an ℝ-linear operator; it fixes the rational basis `e₄−e₆, e₇−e₈` pointwise).
  In their `(T, X)` basis κ is `diag(+1,−1)`; the swap is what κ looks like in the *charged* `(Ω, Υ)`
  basis. The Brandt eigenvectors are the norm basis, not the charged basis. **Fix before any external use:
  keep "κ = sign(S) = J"; restate the Galois line as what it is — the arithmetic map that exchanges the
  labels of the physical and ghost golden modes, i.e. the analogue of `Ω ↔ Υ` only after passing to the
  rational (charge-like) basis, and not itself the Krein operator.** *[flag; no thesis text changed]*
- **Point of contact that IS clean and theirs-compatible:** the finite Krein space `Π₇` with an explicit
  `κ = sign(T₂)`, signature `(8,7)`, `tr κ = 1`, Eichler self-adjointness `BD = DBᵀ` supplying the
  positive form — a toy model of exactly the structure they quantize, with the "mass gap" a theorem
  (Deligne) rather than a lattice observation. Their outlook item 3 (lattice, gap generated like QCD) is
  the place this could plausibly interest them.

## Provenance / status

**Proposed `MANIFEST.md` row (not applied — Authority Rule):**

> | Bateman & Turok 2026, "Escape from Ostrogradsky via Hidden Ghost Parity" (arXiv:2607.00096) → `2607.00096v1.pdf` + `.txt` | **READ in full 2026-08-30** (see `2607.00096_READ.md`) | pulled from arXiv 2026-08-30 after 2608.12210 cited it as the ghost-parity source | Ch4 §4.5.6 pt 4 / Ch11 §11.2.5–6 / Ch12 §12.1.5 — defines κ (= our `J = sign(S)`); κ is O(1,1) charge conjugation, not CPT; flags the Galois-vs-sign(B) conflation in §4.5.6 pt 4 for correction. |
