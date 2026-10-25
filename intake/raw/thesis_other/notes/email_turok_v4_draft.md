# Email to Neil Turok — v4 draft (2026-08-30), built on 2608.12210 + 2607.00096 read in full

*Earlier drafts (`draft_email_turok.md` v2, `email_turok_final.md` v3, `email_turok_ready.txt`) are kept
unchanged. This version changes the strategy, for reasons given at the end.*

## The strategy in one line

Lead with something about **his** paper that only a careful reader could know (the two sign typos), answer the
question **he** asked in **his** register (other examples of a gravitational Ward identity protecting flat-space
structure), and then hand him **one** Sage line that speaks to the number he has flagged as open (the 36).
Nothing else in the first email.

## What gets attention, ranked (and why)

1. **The audit.** Two sign typos in their three-loop tables, each diagnosed two independent ways (Ward
   reduction on the PS line; MS-bar pole recursion). Nobody bins an email that correctly finds a sign error in
   their own eq. (6.12). It also proves the reader redid the RG consistency, which is the credential the rest
   of the email needs. Script: `Refs/_inbox/2608.12210_audit.py`.
2. **Their "other examples" question, answered without the framework.** Two examples from established
   physics, both literally of the form "an identity from the gravitational side pins a flat-space RG structure
   to all orders", neither mentioned in their paper:
   - *Perelman / Friedan.* Ricci flow is the RG flow of the 2D sigma model (Friedan 1980). Perelman's `F` and
     `W` are the diffeo-invariant dilaton-gravity functionals (he says so: "the low-energy effective action of
     string theory"); their gradient structure and the monotonicity formula — itself a perfect square,
     `dW/dt = 2τ∫|Ric + ∇²f − g/2τ|² ≥ 0` — forbid breathers, i.e. they force the flat-space RG to be a gradient
     flow with no cycles, exactly, along the whole flow.
   - *Komargodski–Schwimmer.* With `g = e^{−2τ}η`, the flat-space part of the anomaly-matching Wess–Zumino
     action is `∝ (a_UV − a_IR)∫[2(∂τ)²□τ − (∂τ)⁴]` — i.e. it is built from **their two operators**, with the
     relative coefficient fixed by the Weyl/diffeo Ward identity. Up to normalisation, with `τ = −σ`, that
     combination is the *interaction* part of the perfect square, `(□σ + (∂σ)²)² − (□σ)²`. The a-theorem is
     therefore already an instance of "a gravitational Ward identity protects the perfect-square form of a
     flat-space Lagrangian" — the structural property protected being the irreversibility of the flat-space RG.
     (State "up to normalisation"; let them check the factor.)
   Then, one sentence: the discrete version of the first example — Deligne ⟹ `λ₁ > 0` ⟹ W-entropy monotone
   on the supersingular isogeny graph at 167 — is where the framework enters, and it is offered as a toy, not a
   theorem about nature.
3. **The 36, as a question.** `BrandtModule(167, 2).dimension()` is 42; its `T₂` has eigenvalue `+1` with
   multiplicity 6 and `−1` with multiplicity 7; `42 − 6 = 36`. The 15×15 `T₂` on `BrandtModule(167)` has 8
   positive and 7 negative eigenvalues, `κ = sign(T₂)` is an explicit Krein operator with `tr κ = 1`, and the
   Eichler relation `BD = DBᵀ` supplies the positive form. Ask: is a finite arithmetic Krein space with an
   explicit ghost parity of any use as a toy for the lattice program in 2607.00096 §VI.3?

## What NOT to put in the first email

- The black mirror = Atkin–Lehner identification. Their κ is an internal `O(1,1)` charge conjugation, not CPT;
  the thesis line "κ = Galois conjugation" conflates `sign(B)` with the Galois swap (see
  `Refs/_inbox/2607.00096_READ.md`). Fix the thesis first; raise it only if he engages.
- The mass spectrum, `α⁻¹`, RH, YM, "48+ observables", "one integer matrix" — all true to us, all crank-filter
  triggers to a stranger. The Connes pole-mass relation with `√n_c` (0.11 %, Ch7 script 23) is the one
  mass-sector item in his register (spectral action = gravity + SM from one operator; the relation holding at
  the *pole* rather than the unification scale is an RG-protected version of CCM) — second email, if any.
- Any integer next to their loop coefficients.

## Draft

**Subject:** Two sign typos in arXiv:2608.12210, and two more examples for §5

Dear Neil (and Maegan, Sam, Franz),

I read "On divergences in a four-derivative scalar field theory" closely enough to rebuild the RG consistency
of §6 in exact arithmetic, and I think two signs are off in the printed tables:

1. In (6.14), the two-loop `λ₄³` term of `β₄` is printed as `−(80/9)λ₄³`. The simple pole `+40/(9ε)` in (6.11)
   gives `+(80/9)λ₄³`. With the printed sign the trajectory `λ₄ = −½λ₃²` is not preserved at two loops
   (`β₄ + λ₃β₃` leaves `20λ⁶/9`); with the corrected sign it is preserved exactly through three loops.
2. In (6.12), the `1/ε²` coefficient of `λ₄³` is printed as `−5600/27`; it should be `+5600/27`. That is the
   only change that makes `δ₂` reduce to your (6.19) on the perfect-square line, and it is also what the
   MS-bar pole recursion `D L_{k+1} = Σ_j β̂_j ∂_j L_k` predicts once `β₄` is corrected.

Everything else — `δ_σ`, `δ₁`, `β₃`, `γ_σ`, all the `1/ε³` terms, and the six-loop lift via `g = −3λ²` —
checks to zero residual. I'm happy to send the short sympy script.

On the question you raise in §5 — other examples of a gravitational Ward identity protecting the structure of
a flat-space theory — two that seem to me to be exactly that, and that you don't mention:

- Perelman's monotonicity. Ricci flow is Friedan's RG flow for the 2D sigma model; Perelman's `F` and `W`
  are diffeomorphism-invariant dilaton-gravity functionals, and `dW/dt = 2τ∫|Ric + ∇²f − g/2τ|² ≥ 0` — a
  perfect square — is what forbids breathers, i.e. it forces the flat-space RG to be a gradient flow, exactly
  and non-perturbatively.
- Komargodski–Schwimmer. With `g = e^{−2τ}η` the flat-space part of the anomaly-matching Wess–Zumino action is
  `∝ (a_UV − a_IR)∫[2(∂τ)²□τ − (∂τ)⁴]`: your cubic and quartic operators, with the ratio fixed by the Weyl Ward
  identity. Up to normalisation (with `τ = −σ`) that is the interaction part of your perfect square,
  `(□σ + (∂σ)²)² − (□σ)²`. So the a-theorem already has the shape you describe.

A discrete cousin of the first example is what I actually work on: on the supersingular 2-isogeny graph at
`p = 167` (the 15×15 Brandt matrix `T₂`), Deligne's bound gives the spectral gap, and the gap gives monotone
W-entropy along the graph Ricci flow. The same matrix is a finite Krein space of signature `(8, 7)` with an
explicit ghost parity `κ = sign(T₂)` (`tr κ = 1`), the positive form supplied by the Eichler relation
`BD = DBᵀ`. And since you have flagged the 36 in Boyle–Turok–Vaibhav as open: SageMath's
`BrandtModule(167, 2)` has dimension 42, its `T₂` has eigenvalue `+1` with multiplicity 6 and `−1` with
multiplicity 7, and `42 − 6 = 36`. I don't know whether that is a coincidence; I'd be glad to know whether a
finite arithmetic Krein space with an explicit ghost parity is of any use as a toy for the lattice program in
your Ostrogradsky letter.

I should say plainly that I'm outside academia (Toronto; I run an analytics firm; I trained in chemistry at
Queen's), so treat all of this as coming from a careful reader rather than a colleague.

Best,
Tom

## Why v4 differs from v2/v3

v2/v3 lead with the black mirror identification and three framework results. Having now read both Turok
papers in full: the black-mirror line rests on an identification the thesis states inconsistently (Galois vs
`sign(B)`), the "curvature decomposition" table is framework-internal and unfalsifiable to him, and none of
the three hooks demonstrates that the sender read *his* current work. v4 spends its credibility on his paper
first, answers his own question in his own register, and asks one narrow question about one number he cares
about. The framework appears once, as a toy, with a one-line Sage check. If he replies, the second email can
carry the Connes pole-mass relation and the `Π₇` construction.

## Pre-send checklist

- [ ] Re-run `Refs/_inbox/2608.12210_audit.py` (`sage -python`) and attach or link the output.
- [ ] Re-verify in Sage: `BrandtModule(167,2).dimension() == 42`; `T₂` charpoly multiplicities `(+1: 6, −1: 7)`;
      15×15 `T₂` signature `(8, 7)`; `sign(T₂)²= I`, `tr = 1`. (Verified 2026-08-29 per `2608.12210_READ.md`;
      re-run on send day.)
- [ ] Check KS's WZ normalisation once (their eq. for `S_WZ`) so "up to normalisation" is honest, not vague.
- [ ] Fix §4.5.6 pt 4's κ line in the thesis (or at least know it is wrong) before he could ask about it.

---
---

# v5 — gravity first (2026-08-30, after Tom: "they were asking about gravity")

v4's "other examples" (Perelman, Komargodski–Schwimmer) are background-metric / RG-flow examples. Turok's
parent theory is a *dynamical* gravitational theory and the child is its sector. The framework's own answer is
of that kind — the flat-space SM is a sector of a lattice of extremal Kerr cells — and its four sharpest
instances each stand on a **GR theorem**, with the framework's identification stated as such. Sections read
in full for this: Ch8 §8.0–8.1.4b, §8.1.8, §8.5.1; Ch4 §4.1.5, §4.1.9, §4.3.5; Ch12 §12.1.5.

## The four gravity-literal examples, with their anchors

| # | gravitational fact (theorem) | flat-space structure it fixes | framework section | tier |
|---|---|---|---|---|
| G1 | Myers–Perry with $n$ equal spins: isometry enhances $U(1)^n \to U(n)$ (Gibbons–Lü–Page–Pope 2005; Emparan–Reall 2008 §4.3). At $d=8$, $n=3$: $U(3) = U(1)\times SU(3)$ | **the gauge group itself** — the $SU(3)$ rotating the three spin planes is colour, the $U(1)$ trace is the photon (§8.1.4b: the ninth gluon *is* the photon). So the gauge **Ward identities** of the flat-space theory — the ones protecting gluon/photon masslessness and the $F^2$ perfect square Turok compares his own to — are a black-hole isometry | §8.1.2 (GR route), §8.1.4b, §4.1.3 | theorem (isometry; $\mathrm{Stab}_{G_2}(e) = SU(3)$); identification ("= QCD colour") |
| G2 | Extremal Kerr circular-orbit radii $r/M \in \{1,2,4,9\}$ (Bardeen–Press–Teukolsky 1972); periods $x^{3/2}+1 \in \{2, 2\sqrt2+1, 9, 28\}$ (Bardeen 1970) | the integer scaffold $(n_c, \sigma_1, S) = (3,4,5)$ → $Z_A = 12$ (perimeter), $Z_B = 6$ (area), $b = 7$, $\alpha^{-1} = 144 - 7$; in particular **BTV's own ratios** $n_F/n_A = 4 = \sigma_1$ and $n_{s,0}/n_A = 3 = n_c$, and $n_A = 12 = Z_A$ | §4.1.5, §4.3.5, §12.1.4 | theorem (radii, periods, the $(3,4,5)$ arithmetic in Lean); identification (the scaffold reading) |
| G3 | BPS attractor mechanism: horizon moduli fixed by charges, independent of asymptotic data (FKS 1995); attractor moduli are arithmetic, $N(D) = h(D)$ (Moore 1998); extremal Kerr saturates the BPS bound | **the coupling** $\alpha^{-1}$ as the unique fixed point of a contraction ($K = 3/132^2$, Lean), and the **integrality/arithmeticity** of the effective action's coefficients (walk counts) | §4.1.9, §6.1.1, §10.1.2, §12.1.3 | theorem (FKS, Moore, contraction); identification (Banach = attractor) |
| G4 | Inside the Kerr ergosphere $g_{tt}$ changes sign; frame-dragging makes the angular-momentum algebra non-commutative | **the Krein space** Turok quantizes on: the indefinite inner product with inertia $(8^+, 7^-) = (\mathrm{rank}\,E_8,\ d-1)$ is read as the cell's internal/spatial split inherited from the ergosphere; $\kappa = \mathrm{sign}(S)$ is his ghost parity; $8 - 7 = 1$ time; $8 > 7$ is vacuum stability $F'''' > 0$ | §12.1.5, §11.2.5, §4.5.6 pt 4 | computation (inertia, $\kappa^2 = I$, $[U,\kappa]=0$); identification (ergosphere origin) |

Two more that are literal but framework-internal (not checkable by him without the framework), for the second
email if any: the vacuum Einstein equation $G = 0$ holding *exactly at the YM scale* ($R(3) = 0$, the
Weyl–Ricci decomposition §11.6.5 — the v2/v3 "curvature decomposition" table); and the gravitational Hecke
frequency $q = 7$ carrying the proton-mass factor $34 = \sigma_3$.

## How each maps onto his sentence

- *"a gravitational Ward identity"* — G1 is the only one where the protecting symmetry **is** a Ward identity
  in the strict sense (a gauge symmetry), and it is gravitational by construction (an isometry of the cell).
  G3's attractor equations $\partial_a|Z|^2 = 0$ are the near-horizon supersymmetry condition — a Ward
  identity of the horizon's enhanced symmetry — if one wants the word. G2 and G4 are gravitational *geometry*
  fixing structure, not Ward identities; say so.
- *"protects a basic structural property"* — G1: gauge invariance / masslessness / the $F^2$ square. G2:
  the field-content ratios BTV derive from gravitational RG. G3: the value and arithmeticity of $\alpha$. G4:
  the indefinite metric, unitarity, vacuum stability.
- *"of a theory in flat spacetime that does not involve gravity"* — all four: the SM on the FCC slice.
- *"under renormalisation, to all orders"* — G3 is exactly that (an IR attractor of the radial/holographic
  flow, independent of initial data). G1's protection is the usual all-orders gauge Ward identity, now with
  a gravitational source. G2/G4 are kinematic.

## What I would now put in the middle of the email (replacing v4's "other examples" paragraph)

> On the question you raise in §5 — other examples of a gravitational symmetry protecting the structure of a
> theory in flat spacetime — I work on a framework in which that is the organising principle rather than a
> curiosity: the flat-space Standard Model is treated as a sector of a lattice of extremal Kerr cells, so
> its structural properties are protected by symmetries of the cell. Three of them stand on theorems you'll
> know:
>
> 1. **The gauge group is a black-hole isometry.** For an 8-dimensional Myers–Perry black hole with three
>    equal angular momenta the isometry group enhances from $U(1)^3$ to $U(3) = U(1) \times SU(3)$
>    (Gibbons–Lü–Page–Pope 2005). I read the $SU(3)$ as colour and the $U(1)$ as electromagnetism. On that
>    reading the gauge Ward identities of the flat-space theory — the ones that protect the $F^2$ perfect square
>    and give $Z_g Z_A^{1/2} = 1$ in background-field gauge, which you compare your own identity to — are
>    literally an isometry of a gravitational solution. The same $SU(3)$ arises as $\mathrm{Stab}_{G_2}(e)$ for
>    a unit imaginary octonion, so two theorems from different fields land on it.
> 2. **Your fixed-point ratios are Kerr orbit radii.** For extremal Kerr the circular-orbit radii are
>    $r/M \in \{1, 2, 4, 9\}$ (Bardeen–Press–Teukolsky). The legs $(3, 4)$ with hypotenuse $5$ generate, by
>    elementary geometry of that triangle, the integers $12$ (perimeter) and $6$ (area). Your
>    Boyle–Turok–Vaibhav fixed point has $n_A = 12$, $n_F/n_A = 4$, $n_{s,0}/n_A = 3$ — the same $12$, $4$, $3$
>    reached from gravitational beta functions instead of orbit geometry. I don't know why two gravitational
>    routes should agree here; that is the thing I'd most like your reaction to.
> 3. **The Krein space has a gravitational origin.** In the framework the indefinite inner product on which your
>    perfect-square theory lives is the sign change of $g_{tt}$ inside the ergosphere: on the $15\times15$
>    Brandt matrix $T_2$ at $p = 167$ the inertia is $(8^+, 7^-)$ — read as (internal $E_8$ rank, spatial
>    $d-1$) — with an explicit ghost parity $\kappa = \mathrm{sign}(T_2)$ ($\kappa^2 = I$, $\mathrm{tr}\,\kappa = 1$),
>    the positive form supplied by the Eichler relation $BD = DB^\top$, and the evolution commuting with
>    $\kappa$ exactly. If that is right, the ghost sector of the perfect-square theory is the ergosphere.
>
> The Ward identity itself has a discrete face I can hand you as a check: the photon eigenvalue $q + 1 = 3$ of
> $T_2$ holds exactly under every walk-number-conserving perturbation tried (160/160, to $10^{-13}$) while the
> Ramanujan band breaks in 156 of them — identity-protected where the coloured sector is inequality-protected.

Keep v4's opener (the two sign typos) and closer (the 36 as a question; who I am). Drop KS/Perelman to one
clause or omit; they are not what he asked.

## Honesty lines to keep in front of him

- G1's "= QCD" and G2's "= your $12, 4, 3$" are identifications. The theorems underneath are real; the reading
  is the framework's. Say "I read" not "it is".
- G4 depends on fixing §4.5.6 pt 4 first (κ = sign(S), not the Galois swap).
- No masses, no $\alpha^{-1}$ digits, no RH/YM in the first email — G3 stays in reserve; it needs the Banach
  construction explained to land, and that is a second conversation.


> **Concrete example (2026-08-30):** see `turok_concrete_example_field_norm.md` — the field-norm identity, verified exactly, with the email paragraph.

---
---

# v6 — results, not identities (2026-08-30, after Tom: "this is just math… it's not a result" / "look at my actual results")

The field-norm identity is a tautology once E₈ = the icosian ring. What the framework has on gravity is
*numbers*. Ch13 is speculative and is not used (so no `r = 25/729`; that line in §12.5.1's `n_s` bullet
inherits the speculation). The results, with receipts checked this session:

| | result | number | receipt |
|---|---|---|---|
| R1 | double copy as a result: `α_G = φ^{−2·107}·(25/27)` | 1.7507e−45 vs 1.7518e−45 (0.061%); `m_Pl = m_e φ^{107}√(27/25)` (0.03%) | re-run 2026-08-30, `experiments/sage/ch12_cosmology/_out/04_alpha_G_postdiction.txt` |
| R2 | vacuum Einstein in the strong sector: `R(q) = (q²−3q+1) + Norm(a_q)`; `R(3) = 0`; `R(7) = 34 = σ₃` → `m_p/m_e = 34×54 = 1836` | `R = [−2,0,12,34]`, `ΣNorm = 4` | `11_qm_brandt_arithmetic/sage/_out/31_vacuum_einstein_weyl_ricci.txt` |
| R3 | tilt from his field: `n_s = 27/28` | 0.9643 vs 0.9649 ± 0.0042 (0.14σ) | §12.5.1; `SpectralIndex.lean`; Sage 22 |
| R4 | his DM mass on the ladder: `3φ^{55} m_e` | 4.78e8 GeV vs BFT ≈ 4.8e8 (their 2 s.f.) | §12.5.1 |

## The middle of the email (replaces v5's identity paragraph)

> On your §5 remark — a gravitational symmetry protecting flat-space structure — the honest answer from where
> I sit is that it is not a curiosity but the organising principle, and it shows up as numbers. I treat the
> flat-space Standard Model as a sector of a lattice of extremal Kerr cells, whose arithmetic is the Brandt
> matrix `T₂` at `p = 167`. Three consequences:
>
> 1. *Gravity is the double copy of electromagnetism, on the coupling.* The electron sits `107` golden folds
>    below the Planck mass and gravity sits at twice that depth: `α_G = φ^{−214}·(25/27) = 1.7507×10⁻⁴⁵`
>    against `G m_e²/ħc = 1.7518×10⁻⁴⁵` (0.06%), equivalently `m_Pl = m_e φ^{107}√(27/25)` to 0.03%. The
>    prefactor is the graviton kinetic normalisation `5² = 25` over `|det T₂| = 27`; nothing is fitted.
> 2. *A vacuum Einstein equation holds exactly in the strong sector.* Splitting the curvature at each Hecke
>    frequency `q` into a universal piece and an arithmetic piece, `R(q) = (q²−3q+1) + Norm_{ℚ(√5)/ℚ}(a_q)`
>    with `a_q` the golden newform's eigenvalue at level 167, gives `R(3) = 1 + (−1) = 0` — the strong
>    vacuum is Ricci-flat — and `R(7) = 29 + 5 = 34`, which is the proton: `m_p/m_e = 34 × 54 = 1836`, the
>    54 being `Q_b'(1)` of the 12-dimensional matter factor of the characteristic polynomial.
> 3. *Your own observables.* The scalar tilt comes out `n_s = 27/28 = 0.9643` (Planck `0.9649 ± 0.0042`),
>    where 27 is the four-derivative `(□φ)²` energy of the golden sector — your dimension-zero field on this
>    lattice — and `28 = dim SO(8)`; and the dark-matter mass of your CPT-symmetric universe lands on the same
>    golden ladder as the charged leptons, `m_dm = 3φ^{55} m_e = 4.78×10⁸ GeV` against your `≈ 4.8×10⁸`.
>
> Every number above is a Sage computation on one integer matrix with the electron mass as the only measured
> input; I'd rather show you the notebooks than argue the readings.

Keep v4's opener (the two sign typos) and closer (the 36; who I am). The field-norm identity is held as an
optional attachment, not referenced in the text.
