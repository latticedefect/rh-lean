# What Turok is asking for — arXiv:2608.12210 — and where the thesis already answers it

*Anderson, Bateman, Herzog, Turok, "On divergences in a four-derivative scalar field theory",
12 Aug 2026. Note written 2026-08-29.*

---

## The ask, verbatim (§5, p.14)

> The diffeomorphism invariance of QG and its conformally flat limit (CFQG) yields a Ward
> identity which ensures that the only local term allowed in the action is the integral of the
> four-dimensional Ricci scalar squared. The Ward identity is responsible for protecting the
> perfect square form of the Lagrangian density under renormalisation. It implies the identities
>
>     Z₃ Z_σ^{1/2} = Z₄ Z_σ = 1        (5.8)
>
> **We find it fascinating that a *gravitational* Ward identity can protect a basic structural
> property of a theory defined in flat spacetime, even though that theory does not involve
> gravity. It would be interesting to find other examples.**

Restated §6.3 as `Z_σ = Z₁ = Z₂` (`Z₄ = Z₃² = Z_σ⁻¹`), §7 as `Z_σ Z₃² = Z₃² Z₄⁻¹ = 1`.

What the Ward identity *does* for him, in his own words: it **restricts the form of the action**
to the single-coupling perfect square, and that form is then preserved under renormalisation.

---

## THE ANSWER IS ALREADY WRITTEN — Ch4 §4.5.6, lines 3414–3432

Heading: **"The Ward identity ties points 4 and 5 together"** (Turok slide 16; Sage
`46_perfect_square_H2_dim0_scalar.sage` §5).

> Turok's QG → PS → |φ|⁴₄ correspondence is anchored by a Ward identity: *diffeomorphism
> invariance restricts the form of the Lagrangian in the UV* to the single-coupling perfect-square
> form. The framework's Ward identity is the **row-sum conservation** `B₂(167)·1 = 3·1` — the
> 3-regularity of §5.1.5, current conservation, the constant/Eisenstein mode as the conserved
> photon current — and it does the same three jobs at once:
>
> (i) it **protects the photon** as the massless zero mode of `H` and `H²` (`H·1 = 0`);
> (ii) combined with Gershgorin it forces `H = 3I − B₂ ⪰ 0` (every eigenvalue ≤ 3, self-loop
> diagonal {1,2,1} summing to `σ₁ = 4`, photon saturating the Gershgorin bound at `λ = 3`) — the
> **positivity** that makes the Krein quantization unitary (`deligne_ramanujan_psd`, proved
> Gershgorin + Ward);
> (iii) it **IS time** — the identity-protected Eisenstein mode is the `[111]` axis.
>
> **So Turok's Ward identity (diffeo invariance → perfect-square Lagrangian) and the framework's
> Ward identity (row-sum conservation → protected photon + positivity + time) are the same
> conservation law: the principle that restricts the action to the perfect-square form, protects
> the massless mode, and underwrites the Krein positivity.**

*[computation]* for `B·1 = 3·1` and the Gershgorin bound; *[identification]* for the convergence.

**This is the example he is asking for, already stated as a direct comparison to his own Ward
identity, and it was written before the paper that asks for it.**

---

## The supporting structure, section by section

**Ch4 §4.5.6** — the master section, "The Boyle-Turok CPT-symmetric program — the Atkin-Lehner
involution as the black mirror." Five numbered convergences. Point 4: `κ = sign(B₂(167))` **is**
Turok's Krein operator (`κ² = I`, `tr κ = 1`, signature `(8⁺,7⁻)`, `B` self-adjoint w.r.t. the
Brandt weight form), and his "hidden ghost parity" on the golden pair **is** the Galois conjugation
`√5 → −√5` swapping `1/φ ↔ −φ`. Point 5: the perfect-square operator is `H²`; the photon is its
unique zero mode; orbit-a's four-derivative energy is `27 = |det B₂|`. Then the Ward paragraph
above ties 4 and 5 together.

**Ch7 §7.7.1k0** (line 2906) — the same Ward identity in the beta-function register:
`[W, T₂] = 0` **protects the BTV fixed-point conditions** `β₁ = β₂ = β₃ = 0` that make the
Myers–Perry orbit radii accessible as stable configurations; `F'''' > 0` because `8 > 7`. The
protected structures are perfect squares — `σ₁²=16`, `b²=49`, `rank(E₈)²=64`, `Z_A²=144`,
`H(167)²=225`, `H(263)²=529` — so every framework constant is the square root of a gravitational
orbit radius, and `α⁻¹ = 144 − 7` is the inter-rung subtraction. §7.7.1k0b: **"The cascade
compression is gravity."**

**Ch12 §12.1.4** — BTV. Gravitational betas vanishing force `(n₁, n_{1/2}, n₀', n₀) = (12,48,36,0)`;
residual `β_{1/G}` coefficient `= n_{1/2} − 4n₁ + n₀' = 36`. Verified 2026-08-29:
`dim BrandtModule(167,2) = 42`; `charpoly(T₂)` multiplicities `+1 → 6 = Z_B`, `−1 → 7 = b` (exact
valuations); `42 − 6 = 36 = Z_B² = n_c Z_A`; ratios `4 = σ₁`, `3 = n_c`; dof `12:48:72 = 1:σ₁:Z_B`.
The anomaly nullspace is one-dimensional with ray `(1 : σ₁ : 0 : n_c)`.

**Ch11 §11.2.4/§11.2.5/§11.2.6** — the probability spine (one conservation law → Markov, Born,
OS-3), the Krein space `Π₇`, the ghost decoupled by `[U, J] = 0`.
**Ch11 §11.6.8 / §11.6.8e** — Ward is time (Pillar 1); the QG layer, `[W, H²] = 0`.
**Ch4 §4.6.6** — Ricci flow, surgery `15 = 12 + 3`, Deligne ⟹ `λ₁ > 0` ⟹ `dW/dt ≤ 0`.
**`11_qm_brandt_arithmetic/turok_convergence_synthesis.md`** — the spine document.

---

## Checked exactly on 2026-08-29

- `[W, B] = 0`, `[W, H²] = 0`, `W² = I`, `tr W = 11 = β₀`, spectrum `(13, 2)`.
- Golden block `= ker(B² + B − I)`, integer basis `e₄ − e₆`, `e₇ − e₈`, entirely inside `W = −1`;
  support `{4,6,7,8}` lies inside the Ricci-flow core, shed coordinates exactly `0`, so §4.6.6's
  "100 % of the golden weight in the core" is algebraic, not numerical.
- `|det B₂| = 27` = orbit-a's four-derivative energy. `Tr(core) = 1`, `Tr(shed) = 3`,
  `Tr(full) = 4`, ratio `1/4`; `det(core) = 21 = n_c b`.
- Photon core fraction `= 12/15 = 4/5` exactly — but only because the photon is the all-ones
  vector and 12 of 15 vertices survive, so §4.6.6's "80 %" carries no information beyond the
  vertex ratio.

## Traps

- Their `φ⁴` is the scalar quartic coupling; the framework's `φ⁴` is the golden ratio to the
  fourth (`φ⁴ + 1/φ⁴ = 7 = b`). Unrelated symbols — R3 vocab-density failure mode.
- Do not mine their beta coefficients (`5`, `30`, `192ζ₃ + 617/2`, …). MS-bar ζ-value loop
  constants; the `5` next to `S = 5` is exactly what R3 retracts.

## Nearest unworked thread in his register

Their `Z₁ = Z₃Z_σ^{3/2} = 1` to all orders follows from the cubic vertex being a **Gram
determinant**, `V₃ = −2 det[[p₁², p₁·p₂],[p₂·p₁, p₂²]]`. §11.6.8f gives the framework's gauge
cubic as `N_{B₃} = 18 = n_c Z_B` and the graviton cubic as `Z_B² = 36`. Whether the walk-count
cubic carries a Gram-determinant form is checkable and unchecked. Also free to adopt: their §4
proves shift symmetry ⟹ Euclidean IR finiteness off-shell to all orders — the framework already
holds shift symmetry at theorem-grade on the other consequence (photon = Goldstone).
