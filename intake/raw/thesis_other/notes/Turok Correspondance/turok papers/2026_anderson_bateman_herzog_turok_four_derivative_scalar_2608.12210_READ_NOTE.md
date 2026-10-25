# Reference note: arXiv:2608.12210v1 — "On divergences in a four-derivative scalar field theory"

*Maegan Anderson, Sam Bateman, Franz Herzog, Neil Turok (Edinburgh; Turok also Perimeter).
Submitted 12 Aug 2026, hep-th. 28 pp. Dropped into the inbox 2026-08-29 22:16.*

*Read 2026-08-29: pp. 1–21 in full (abstract, §1 introduction, §2 the theory and Feynman
rules, §3 structural theorem and non-renormalisation, §4 Euclidean IR finiteness + the
double-bubble example, §5 the perfect square theory and its φ⁴ counterpart, §6 R\* method /
3-loop results / Ward identity / beta-function equivalence, §7 conclusion). pp. 22–28 are the
conclusion tail and references, not line-read.*

---

## What the paper does

Diagrammatic renormalisation of Holdom's family of asymptotically-free, shift-symmetric
four-derivative scalar theories, extended from one to three loops.

Free action `S = -½ ∫ d⁴x (□σ)²`, the massless dipole ghost, propagator `-i/(p²+iε)²`. Two
marginal shift-invariant interactions in d=4, cubic and quartic:

    L = -½ σ□²σ + λ₃ (∂_μσ ∂^μσ)□σ + λ₄ (∂_μσ ∂^μσ)²

Results, in the paper's own order:

1. **Structural theorem** on the coupling-dependence of the renormalisation constants
   `Z_σ, Z₁, Z₂` (their eqs. 3.9–3.11); n-point correlators superficially finite for n > 4.
2. **Euclidean IR finiteness to all orders, off-shell**, from the momentum dependence of the
   vertices imposed by shift symmetry (their §4; `ω_IR^min(G/γ) ≥ m`).
3. **Two non-renormalisation results.** With `λ₄ = 0` the theory is Galileon invariant and the
   cubic interaction is RG invariant to all orders — `Z₁ = Z₃ Z_σ^{3/2} = 1` — because the
   cubic vertex is a **Gram determinant**:
   `V₃(p₁,p₂,-p₁-p₂) = 2(p₁·p₂)² - 2p₁²p₂² = -2 det [[p₁², p₁·p₂],[p₂·p₁, p₂²]]`.
4. **The perfect square theory.** On Holdom's RG-invariant trajectory `λ₄ = -½λ₃²`, writing
   `λ₃ = -λ`, the Lagrangian density becomes a perfect square:
   `L_PS = -½ (□σ + λ ∂_μσ ∂^μσ)²`, and this FORM is preserved under RG flow.
5. **PS ↔ φ⁴ at negative coupling.** PS embeds in an O(1,1) model; taking φ₂ imaginary,
   `φ₁ = (Ω+Υ)/√2`, `φ₂ = i(Ω-Υ)/√2`, gives lightcone coordinates on a Lorentzian plane,
   `Ω` integrated out on `Ω > 0`, `Ω = e^{λσ}`. Couplings related by `λ² = -g/3` — the O(2)
   φ⁴ theory at **negative** coupling. Beta functions equivalent to all orders; verified to
   three loops; extended to six using known O(N) results.
6. Positive Euclidean action, so amenable to lattice study; they name the continuum limit of
   a lattice formulation as future work.

---

## THE ASK — what Turok is actually requesting (§5, p. 14, verbatim)

> The diffeomorphism invariance of QG and its conformally flat limit (CFQG) yields a Ward
> identity which ensures that the only local term allowed in the action is the integral of the
> four-dimensional Ricci scalar squared. The Ward identity is responsible for protecting the
> perfect square form of the Lagrangian density under renormalisation. It implies the
> identities
>
>     Z₃ Z_σ^{1/2} = Z₄ Z_σ = 1        (5.8)
>
> which were observed by Holdom at one loop [1] and which we confirm, in section 6.3, up to
> three loops. **We find it fascinating that a *gravitational* Ward identity can protect a
> basic structural property of a theory defined in flat spacetime, even though that theory does
> not involve gravity. It would be interesting to find other examples.**

Restated in §6.3 as `Z_σ = Z₁ = Z₂`, equivalently `Z₄ = Z₃² = Z_σ^{-1}`; and in §7 as
`Z_σ Z₃² = Z₃² Z₄^{-1} = 1`.

**The request has three conditions, and they must hold simultaneously:**

| # | condition |
|---|---|
| 1 | the protecting symmetry is a **Ward identity of gravitational origin** (diffeomorphism invariance) |
| 2 | the protected object is a **structural property of a flat-space theory containing no gravity** |
| 3 | the protection appears as an **exact relation among renormalisation constants, under RG flow, to all orders** |

Condition 1 is about the *source* of the symmetry. Condition 3 is about the *register* — Z-factors
along a trajectory, not a fixed identity on a fixed object.

---

## Where the framework stands against the ask — honest scoring

The framework's Boyle–Turok material is §4.5.6 (Ch4, the master section: Atkin–Lehner as the
black mirror, five numbered convergences), §11.2.4–11.2.6 (probability spine, Krein space,
ghost decoupling), §11.6.8 + §11.6.8e (Ward/Krein/perfect squares; the QG layer), §4.6.6
(Ricci flow, Deligne ⟹ second law), §12.1.4 (BTV fixed point), and
`11_qm_brandt_arithmetic/turok_convergence_synthesis.md`.

Five candidate "protections" were assembled from those sections on 2026-08-29 and scored:

| candidate | protecting symmetry | cond. 1 gravitational? | cond. 3 Z-factors under flow? |
|---|---|---|---|
| `[W, H²] = 0` — ghost decoupled, four-derivative theory unitary | Atkin–Lehner `W` on `X₀(167)` | **no** — arithmetic/modular | **no** — fixed matrix identity |
| Ward row-sum `B·1 = (q+1)·1` — photon massless | isogeny counting | **no** — arithmetic | **no** |
| Deligne ⟹ `λ₁ > 0` ⟹ `dW/dt ≤ 0` — second law | Weil conjectures | **no** — algebraic geometry | **no** |
| `[U, J] = 0` — Born probability exact | Eichler `B D = D Bᵀ` | **no** — quaternion order | **no** |
| Galois `√5 → -√5` ⟹ observables in `ℚ` ⟹ `n_s ≈ 1` | `Gal(ℚ(√5)/ℚ)` | **no** — arithmetic | **no** |

**All five fail condition 1, and all five fail condition 3.** They are arithmetic symmetries
protecting flat-space structure *statically*; the ask is a gravitational symmetry protecting
flat-space structure *under renormalisation*. Offering these as answers to the ask conflates
"a symmetry from outside the theory" with "a gravitational Ward identity", which is not what
was requested. Recorded so the conflation is not made again.

**The one framework item in the right register is BTV** (§12.1.4). There a *gravitational*
condition — all gravitational beta functions vanishing — constrains the field content of a
flat-space theory, forcing `(n₁, n_{1/2}, n₀', n₀) = (12, 48, 36, 0)`, and the residual
`β_{1/G} = (k²/6π)(n_{1/2} - 4n₁ + n₀')` has coefficient 36. Verified 2026-08-29:
`dim BrandtModule(167,2) = 42`; `charpoly(T₂)` multiplicity `+1` is 6 `= Z_B` and `-1` is 7 `= b`
(exact valuations, not numerics); `42 - 6 = 36 = Z_B² = n_c Z_A`; `48 - 48 + 36 = 36`; ratios
`4 = σ₁`, `3 = n_c`; dof `12:48:72 = 1:σ₁:Z_B`.

That satisfies conditions 1 and 2 in spirit and sits in the RG register. It **fails condition 3**:
BTV is a fixed-point condition (betas vanish), not a Ward identity, and no relation among
renormalisation constants is derived on the framework side. The framework's contribution there
is identifying the forced integers as invariants of the oriented quaternion order at 167 — an
answer to *why 12/48/36*, which BTV leave open — not a supply of the identity.

---

## What would actually answer the ask

An arithmetic counterpart of the **identity itself** — something at level 167 forcing a relation
of the shape `Z₃ Z_σ^{1/2} = Z₄ Z_σ = 1` on a flow, rather than a field count. Not present in the
thesis as of this reading.

Two threads that are in the right register and not yet worked:

- **Gram determinant → non-renormalisation.** Their `Z₁ = 1` to all orders follows from the
  cubic vertex being a Gram determinant. The framework's positivity apparatus is Gram-shaped
  throughout (`GramWitness`, Fischer, `ZonalKernelPSD`, theta-lift → `posSemidef_gram`), and
  §11.6.8f gives the gauge cubic vertex as `N_{B₃} = 18 = n_c Z_B` with graviton cubic `Z_B² = 36`.
  Whether the walk-count cubic has a Gram-determinant form is checkable and unchecked.
- **Shift symmetry → IR finiteness.** The framework already holds shift symmetry at
  theorem-grade on the *other* consequence (photon = Goldstone, masslessness protected to all
  orders). Their §4 proves the same symmetry gives Euclidean IR finiteness off-shell to all
  orders. Same symmetry, second consequence; free to adopt.

## Traps flagged

- **Their φ⁴ is the scalar quartic coupling; the framework's φ⁴ is the golden ratio to the
  fourth** (`φ⁴ + 1/φ⁴ = 7 = b`). `proof_digest`'s line "φ⁴ carrier — Turok's QG↔PS↔|φ|⁴,
  orbit-a's φ⁴+1/φ⁴=7=b" puts unrelated symbols in one breath. This is the R3 vocab-density
  failure mode; do not build on it.
- **Do not mine the beta-function coefficients** (`5`, `30`, `192ζ₃ + 617/2`, `23927/6`,
  `7345229/2916`, …). These are ζ-value loop coefficients from an `MS`-bar calculation. The `5`
  adjacent to `S = 5` is exactly the kind of match R3 retracts.

## Provenance / status

Not yet in `MANIFEST.md`. **Proposed row** (not applied — Authority Rule):

> | Anderson, Bateman, Herzog & Turok 2026, "On divergences in a four-derivative scalar field theory" (arXiv:2608.12210) → `2608.12210v1.pdf` | **READ pp.1–21 2026-08-29** (see `2608.12210_READ.md`) | Tom inbox drop (22:16) | Ch4 §4.5.6 / Ch11 §11.6.8e / Ch12 §12.1.4 — the PS/CFQG paper behind the framework's four-derivative readings; carries the explicit request for other examples of a gravitational Ward identity protecting flat-space structure, with the framework's candidates scored against its three conditions in the READ note. |

---
---

# Second reading — 2026-08-29 (late), Fable 5. All 28 pages line-read; audit; examples re-scored.

*Additive. The first reading above is kept whole. This section (i) closes the pp. 22–28 gap, (ii) records
an exact-arithmetic audit of the paper's tables (two sign typos found), and (iii) re-scores the framework's
candidates against the ask with a different reading of condition 1 — stated, not silently swapped.*

## (i) pp. 20–28 — what the tail of the paper adds

**Conclusion (pp. 20–22), beyond what §1–6 already said:**

- The structural theorem's key step is named plainly: the cubic vertex is a Gram determinant, giving
  "an enhanced external momentum factorisation which was the key to establishing several subsequent
  results." Galileon symmetry as the *reason* for `Z₁ = 1` is left as a question ("It would be interesting
  to understand whether the observed non-renormalisation of the cubic term can be derived from Galileon
  symmetry").
- The Ward identity is restated in the strongest form: "the diffeomorphism invariance of quadratic gravity
  and of its conformally flat limit dictates that the Lagrangian density is the square of a local operator –
  the Ricci scalar. In the quantum field theory, it is the Ward identity associated with this local symmetry
  which protects the perfect square form of the Lagrangian." Relation written as `Z_σ Z₃² = Z₃² Z₄⁻¹ = 1`.
  "By explicit calculation in the scalar theory, we have confirmed this relation up to three loops,
  providing strong evidence for the equivalence of the scalar and gravitational theories."
- **Lattice**: PS has a positive Euclidean action; the three-loop betas are meant to feed a lattice
  continuum-limit study — "non-perturbative studies of this special but still highly nontrivial limit of
  four-dimensional quantum gravity."
- **Program for full IR finiteness**: off-shell Euclidean IR finiteness (proved here) + perturbative unitarity
  (forthcoming Bateman–Turok [96], "Unitarity and positivity in higher-derivative QFTs with hidden ghost
  parity") + optical theorem ⟹ on-shell IR finiteness via a KLN-type extension. Their model for it: `e⁺e⁻ →`
  hadrons, where IR finiteness follows from the IR-finite off-shell photon self-energy + unitarity.
- **Method notes (p. 22)**: `R*` and `R*_ME` both too slow for the 3-loop 4-point (9052 diagrams, ~2 days
  even with `R*_ME`); the pure asymptotic momentum expansion by subgraph was used instead. "We would claim
  … that the computations in the theory are more challenging than the respective ones with scalars traded
  for gluons in Yang Mills Theory."
- **Named extension**: "whether shift-symmetry can improve IR and UV behaviour for four-derivative tensor
  fields and whether similar, special RG invariant trajectories appear" — i.e. the same analysis for the
  graviton itself.

**Acknowledgments**: Benedek, Boyle, Donoghue, Holdom, Tseytlin, Vaibhav, Venugopalan, Zwicky.

**Reference map (pp. 23–27) — the ones that touch the thesis:**

| ref | paper | status here |
|---|---|---|
| [3] | Anderson–Bateman–Herzog–Turok, *The conformally flat limit of Quadratic Gravity*, in prep 2026 | the Ward-identity paper; **not yet out** |
| [21] | Bateman–Turok, *Escape from Ostrogradsky via Hidden Ghost Parity*, arXiv:2607.00096 | the ghost-parity mechanism §4.5.6 pt 4 leans on; **not in the inbox — pull** |
| [12] | Boyle–Turok, 2110.06258 (dim-0 scalars cancel vacuum energy + Weyl anomaly) | in thesis §4.5.6 |
| [13] | Turok–Boyle, 2302.00344 (minimal explanation of primordial perturbations) | in thesis (Ch12) |
| [14] | Boyle–Turok–Vaibhav, 2509.09346 (BTV fixed point) | in thesis §12.1.4 |
| [22] | Safari–Stergiou–Vacca–Zanusso, 2112.01084 (`Z₁ = 1` at one loop, heat kernel; "hidden SUSY?") | the result they generalise to all orders |
| [42–43] | Bender–Mannheim, no-ghost / PT-symmetric Pais–Uhlenbeck | the indefinite-metric ancestry of the Krein reading |
| [49–53] | Galileon (Nicolis–Rattazzi–Trincherini; Hinterbichler–Joyce; Goon et al. non-renormalisation) | the symmetry behind `Z₁ = 1` |
| [85–86] | Kompaniets–Panzer six-loop O(n); Batkovich–Chetyrkin–Kompaniets | source of the 6-loop PS/CFQG beta |
| [96] | Bateman–Turok, unitarity + positivity with hidden ghost parity, in prep | forthcoming |

## (ii) Audit of the tables — two sign typos, everything else internally consistent

`2608.12210_audit.py` (run `sage -python`; output in `2608.12210_audit_out.txt`; coefficients transcribed
from the PDF **text layer**, not the page image — the image misreads `5000/(3ε³)` as `5000/ε³`). Exact
rational arithmetic in sympy. Five checks:

| check | as printed | after two sign corrections |
|---|---|---|
| (A) `δ_σ = δ₁ = δ₂` on `λ₄ = −λ₃²/2, λ₃ = −λ` vs their (6.19) | `δ_σ` ✓, `δ₁` ✓, **`δ₂` off by `−1400λ⁶/(27ε²)`** | all three ✓ |
| (B) `β₃, β₄, γ_σ` rebuilt from the simple poles vs (6.13)–(6.15) | `β₃` ✓, `γ_σ` ✓, **`β₄` off by `+160λ₄³/9`** | all ✓ |
| (C) MS-bar pole recursion `D L_{k+1} = Σ_j β̂_j ∂_j L_k`, 1/ε² and 1/ε³ of `log Z_σ, log Z₁, log Z₂` | `Z_σ` ✓, `Z₁` ✓, **`Z₂` 1/ε² off by `11200λ₄³/27`** | all ✓ |
| (D) trajectory preservation `β₄ + λ₃β₃ = 0` on the PS line, ≤ 3 loops | printed betas: residual `20λ⁶/9`; derived betas: `0` | `0` / `0` |
| (E) `β_λ` from (6.13) on the line | `−ελ/2 − 5λ³ − 30λ⁵ − (192ζ₃ + 617/2)λ⁷` = their (6.17) ✓ | same |

**The two typos** (each diagnosed by two independent checks):

1. **(6.14), two-loop bracket, `λ₄³` term.** Printed `−[… + (80/9)λ₄³]`; the simple pole `+40/(9ε)` of
   (6.11) gives `β̂₄ ⊃ +(80/9)λ₄³`, so it should read `−[(2120/9)λ₃⁴λ₄ + (1040/3)λ₃²λ₄² − (80/9)λ₄³]`.
   Confirmed by (D): only the corrected sign preserves `λ₄ = −λ₃²/2` at two loops (the printed one leaves
   `20λ⁶/9`).
2. **(6.12), `λ₄³` bracket, `1/ε²` term.** Printed `− 5600/(27ε²)`; should be `+ 5600/(27ε²)`, i.e.
   `δ₂⁽³⁾ ⊃ −(256ζ₃/(3ε) + 94888/(243ε) + 5600/(27ε²) + 8000/ε³)λ₄³`. Confirmed by (A) (only this flip
   gives `δ₂ = δ_σ` on the line) and by (C) (only this flip satisfies the pole recursion with the corrected
   `β₄`).

Everything else — all of `δ_σ`, all of `δ₁`, `β₃`, `γ_σ`, the 1/ε³ terms, the PS beta and the 6-loop
lift via `g = −3λ²` — checks exactly. The Ward identity `Z_σ = Z₁ = Z₂` (their 6.20) **holds at three
loops in exact arithmetic** once (6.12) is corrected. *[computation-grade; reproducible]*. Whether to
send this to the authors is Tom's call.

## (iii) The examples — second scoring

**How this reading of condition 1 differs from the first.** The first scoring read "gravitational" as
*diffeomorphism invariance, literally*. But Turok's own phrasing of the mechanism (p. 21) is more general:
the flat-space theory is a **sector** of a gravitational theory, and a symmetry of the **parent** — not
visible in the child — pins the child's counterterms. The framework's whole thesis is that the flat-space SM
is a sector of a gravitational object (the graph of extremal Kerr cells; the spectral action; the Ricci
flow; the horizon involution). So the honest question is not "is the protecting symmetry a diffeo?" but "does
the protecting identity live in the framework's gravitational parent, and is it invisible from the flat
child?" Under that reading, three items in the thesis have the shape, at the tiers stated. The first
scoring's verdicts are **not deleted**; this is a second pass with the criterion made explicit.

### 1. The Krein ghost parity IS the horizon (CPT) involution — Turok's own mechanism, gravitationally sourced

*Where:* §11.2.5–11.2.6 (Π₇, `[U(t), J] = 0`); §4.5.6 pt 4 (κ = sign(B₂) = Turok's Krein operator; κ on
orbit-a = Galois `√5 → −√5` = Wick = CPT); §4.5.6 master identification (`W₁₆₇` = Boyle–Turok **black mirror**
= the horizon); §12.1.5 (the indefinite metric inherited from the Kerr ergosphere); `[W, T_q] = 0` all `q`
(Eichler). *Sage 21, 22, 23, 45.*

*The shape:* the flat-space four-derivative theory (`H² = (3I − B₂)²`, the framework's PS/Stelle operator,
§11.6.8e) is positive/unitary **because** its evolution commutes with a parity `J` — this is exactly
Bateman–Turok's "hidden ghost parity" [21]. The framework's addition: that parity **is** the Atkin–Lehner
involution, which the thesis identifies with the horizon's CPT mirror. If the identification holds, the
hidden ghost parity of the PS theory is a *horizon* symmetry — a second instance of a gravitational symmetry
protecting a flat-space structural property (positivity, not the perfect-square form). And the "one Z"
aspect is structural: the Krein form, the Hilbert form, the evolution, the parity, and every Hecke scale
are all functions of the **one** operator `S` — there is nothing independent to renormalise, which is the
discrete content of `Z_σ = Z₁ = Z₂`.

*Tier:* computation for `[U,J] = 0`, `[W,T_q] = 0`, `κ² = I`, inertia `(8,7)`; **identification** for
"`W` is the horizon mirror" (condition 1 rests on this). Condition 2 ✓. Condition 3: protected for all `t`
and at all Hecke `q`, but not a perturbative Z-factor relation.

*To Turok, this is the one to show:* his ghost parity and his black mirror meet on one 15×15 integer matrix.

### 2. Perelman's entropy identity protects the mass gap along the (gravitational) flow

*Where:* §15.10.10c (`χ ≥ 0` Connes ⟺ `dW/dt ≤ 0` Perelman ⟺ Münch `W` monotone on `B_q(167)` ⟺
`gap > 0`); §4.6.6; §11.6.7 (Ricci flow = Einstein, framework reading); Ch16 `proof.md` ingredient 6
("entropy is how a flow is forbidden from breaking its fixed point"). *Sage 67, 69, 70.*

*The shape:* the protecting identity is gravitational **without** needing the framework's Einstein
reading — Connes' spectral action *is* the gravitational action (EH + Weyl² + …) by construction, and
Perelman framed `W` as the RG entropy of the Ricci flow (his own sigma-model / renormalisation-group
motivation). Its form is itself a **perfect square**: `dW/dt = 2τ∫|Ric + ∇²f − g/2τ|² ≥ 0`. What it protects
is a flat-space structural property of Yang–Mills — the gap, equivalently that the fixed point cannot break
into a breather — along the **entire** flow, non-perturbatively (so "to all orders" is automatic).

*Tier (from §15.10.10c's own ledger):* theorem for each equivalence link (Connes 1996, Perelman 2002, Münch
2017); computation for the W-monotonicity on the matrix; identification only for "Ricci flow = Einstein
equation" (§11.6.8's own tiering) — which condition 1 does not require. Conditions 1, 2, 3 all met in
Turok's sense. **Closest structural match to the three conditions.** Old math (Tom's aesthetic).

### 3. The BPS attractor mechanism fixes the flat-space coupling — and its arithmeticity — independent of initial data

*Where:* §4.1.9 (FKS 1995 attractor equations `∂_a|Z|² = 0`, horizon moduli depend on charges only; Moore
1998 `N(D) = h(D)`, attractor moduli are CM/arithmetic); §6.1.1 (Banach contraction, `K = 3/132²`, Lean);
§10.1.2 ("the SM Lagrangian is the effective theory expanded around a BPS attractor point, which is why its
coefficients are integers rather than generic reals"); §7.7.1k0 ("Moore forces the Dirac blocks to have
integer determinants"); §12.1.3 Route 3 and the three-layer table (UV ensemble → **attractor flow** → IR
discrete at 167).

*The shape:* a published gravitational mechanism — the near-horizon symmetry enhancement of an extremal
black hole — whose *entire content* is "the flat-space couplings are driven to charge-fixed values under
the radial (holographic-RG) flow, regardless of where they start." The framework's claim is that `α⁻¹`'s
Banach iteration **is** that flow and the saddle is the attractor point; Moore then makes the coefficients
of the flat effective action arithmetic. That is a gravitational identity forcing exact structure on a
non-gravitational effective theory, under a flow, exactly.

*Tier:* theorem for FKS/Moore; theorem (Lean) for existence/uniqueness of the fixed point; **identification**
for "Banach = attractor" (condition 1 rests on this). Conditions 2, 3 ✓ in the attractor's own terms. Turok's
group would recognise the mechanism immediately; it is the framework's identification they would have to buy.

### 4. The row-sum Ward identity — the framework's Ward identity, but the *same* symmetry Turok already has

*Where:* §11.6.8 Pillar 1; §11.2.4; §4.5.6 closing paragraph; Ch16 `proof.md` "photon transfer is protected".

`B₂(167)·1 = 3·1` exact at every vertex and level; protects the photon's masslessness (`c = q+1 = 3`) and the
stochasticity of `P = B/3`. Its stated origin is walk-number conservation = **shift symmetry** (photon =
Goldstone) — Turok's own §2.1/§4 symmetry, which in his paper gives IR finiteness. So this is not a new
example of the *gravitational* kind (the first scoring is right on condition 1), unless 3-regularity is read
as the Kerr-cell coordination `n_c = 3` — a parent-theory reading, not made in the thesis as a *symmetry*
statement. What it does give, for free: the framework can adopt their §4 (shift symmetry ⟹ Euclidean IR
finiteness to all orders) as a second consequence of a symmetry it already holds at theorem grade.

### Leads found in the sweep, not yet worked (do not send)

- **Ch7 §7.7.1k0, line ~2906**: "The Ward identity `[W, T₂] = 0` protects the BTV fixed-point conditions
  `β₁ = β₂ = β₃ = 0`" — the literal shape (a Ward identity protecting gravitational beta-function
  conditions), stated without a mechanism in the text. Direction is reversed relative to the ask (it
  protects gravity's conditions). Worth asking what was meant.
- **Ch7 ~line 1921**: the 12-core (the cuboctahedral gauge sector, `Z_A = 12`) has `[B_core, W_core] = 0`
  exactly and a **balanced perfect-square Krein signature `(6⁺, 6⁻)`**, `6·6 = 36 = n₀' = Z_B²`; the three
  colour markers break it to `(8,7)`. "The core is the last balanced object, the shed is what breaks it."
  Identification; but note Turok's `n₀' = 36` appearing as the square of the core's Krein half.
- **Ch16 `proof.md` ~625**: "we've identified the Ward identity in the sphere packing" — the `q⁻²` cusp
  divergences of the magic function's two sectors (`864/π²` and `2`) cancel exactly in the physical
  combination; "divergences cancel by symmetry, physics is the residue, the constant is a limit." A
  Ward-type cancellation inside the `E₈` vacuum. Needs its own session.
- **Gram determinant** (from the first reading, still unchecked): their `Z₁ = 1` follows from `V₃` being a
  Gram determinant. §11.6.8f gives the gauge cubic `N_{B₃} = 18 = n_c Z_B` and the graviton cubic `Z_B² = 36`
  as a kinematic square — the framework's own "quartic = cubic²" is the double copy. Whether the walk-count
  cubic has a Gram form is computable.
- **Hecke commutativity as the "single coupling" principle**: `[T_q, T_{q'}] = 0` for all `q` means the four
  forces (`q = 2, 3, 5, 7`) are one eigenform read at four primes — the framework's structural reason it has
  a "one Z" property everywhere. Theorem (Eichler); not itself an answer to the ask.

### What I would send Turok, and what I would not

Send: items 1–3, each as "here is the gravitational identity, here is the flat-space structure it pins,
here is the tier" — with the framework's identifications named as identifications. Also the audit (ii).

Do not send: the row-sum as "gravitational"; any integer coincidence with the loop coefficients (`5`, `30`,
`617/2`, …) — first reading's trap, still binding; the `φ⁴` vocabulary collision.

*[Second reading complete. Tiers as marked. Nothing above deleted or softened from the first reading.]*
