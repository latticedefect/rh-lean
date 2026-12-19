# The Wilson loop and the Hecke edge: from one link to the Ramanujan ladder (2026-12-19)

*What was proved on 2026-12-18 and 2026-12-19, starting from Seth Schultz's note "The one-link Wilson ratio lies below the
matched Hecke edge". This is a record, not a claim about the Riemann Hypothesis or about Yang–Mills. §11 names what is
not proved.*

Written on 2026-12-19 at `main` @ `b904cce7e` (Lean `v4.33.1`, Mathlib `0df444a`).

**Where the axiom lines come from.** Every theorem quoted from the four new modules has its axiom line in
`intake/raw/plans_2026-12-18/seth_wilson_notes/axioms.out`, printed by `Axioms.lean` in the same folder. **std** stands for
the printed line `[propext, Classical.choice, Quot.sound]`, Lean's three standard axioms. All 130 theorems print std. A line
with `sorryAx` would mean the theorem rests on an open statement; none does. The numbers in §5.5 are logarithms of
values in receipt `compute/receipts/2026-12-14_hecke_angle_law/`, or closed forms.

**The modules** are all in `Vendor/Whole/Dec18/SethWilsonNotes/`, and every one is std. Five are new; `TorusTwoD.lean`
is ym_gap's, moved into the tree unchanged.

| module | namespace | theorems | what it does |
|---|---|---|---|
| `WilsonEdgeODE.lean` | `RH.WilsonEdgeODE` | 35 | closes the open half of the Wilson–Hecke chain (§4) |
| `WilsonLoops.lean` | `RH.WilsonLoops` | 19 | Wilson loops of class laws: the area law and its tensions (§5) |
| `BrandtLoops.lean` | `RH.BrandtLoops` | 23 | the Brandt graph's Hecke operators and Ihara cycles against the Wilson string (§6) |
| `TensorLoops.lean` | `RH.TensorLoops` | 12 | the same on the tensor geometry: bands, scales, Kerr rungs (§7) |
| `TorusTwoD.lean` | `YangMills.TorusTwoD` | 27 | ym_gap's 2D torus @ `8fa5111551`, unchanged (§8) |
| `WilsonTorus.lean` | `RH.WilsonTorus` | 14 | the 2D torus carried by the Wilson law and the Hecke law (§8) |

---

## 1. Summary

- **One number, five readings** (§3). The number is `sech η = 2√q/(q + 1)`, with `η = ½ log q`. Each reading below is a
  Lean theorem:
  - the one-link SU(2) Wilson ratio at the bridge coupling `β*(q)`;
  - the Ramanujan bound over the trivial eigenvalue of a `(q + 1)`-regular Hecke operator;
  - the geometric mean over the arithmetic mean of the two Kerr horizons of rung `q + 1`;
  - the cap on every correlation rate of the class route;
  - the one-step Ihara weight of a Ramanujan mode, relative to the vacuum.
- **Seth's chain is a theorem** (§4). At every coupling matched at spin ½ and every spin `k ≥ 2`:
  `0 < W_k < H_k < W₁ᵏ`. Here `W_k` is the one-link Wilson ratio and `H_k` the Hecke edge. The last open piece,
  `W_k < H_k` for `k ≥ 3`, is closed by Seth's ODE comparison, rebuilt on the tree's Bessel integrals.
- **Wilson loops have an area law with computable tensions** (§5). Composing class laws by the SU(2) character product
  formula makes the spin ratio multiplicative. So a loop through `A` plaquettes has ratio `W_k(β)^A`, with string tension
  `σ_k = −log W_k`. Three consequences:
  - at `β*(q)` the fundamental tension is `log((q + 1)/(2√q))`;
  - the Hecke edge's tension `τ_k = −log H_k` lies strictly between `kσ₁` and `σ_k`;
  - the Hecke angle law's own loops vanish at odd spin, and its adjoint loops decay at `log 3q` per plaquette.
- **The Brandt graph's Hecke operators are Wilson-loop characters** (§6). `T_{q^k}` acts on a Satake eigenvector by
  `q^{k/2} U_k(cos θ)`, the spin-`k/2` character.
  - Every Ramanujan cusp mode is suppressed against the vacuum by at least `H_k`. That is strictly below the 2D Wilson
    fundamental area law `W₁(β*)ᵏ`.
  - Ihara's cycle weight of a cusp mode at length `m` is at most `sech(mη) ≤ W₁(β*)ᵐ` of the vacuum's.
  - At level 167 this holds for every cusp eigenvector of `B₂(167)`.
- **The 2D torus** (§8). ym_gap's two-dimensional SU(2) torus, `Z(A) = Σ_j a_j^A`, runs on the one-link Wilson law.
  - Its weights are `a_j = W_j(β)`, and Seth's chain supplies their axioms at every positive coupling.
  - Its partition function is the sum over spins of our planar Wilson loops, and each compression composes four
    plaquettes.
  - Its time defect falls as `e^{−σ₁(L² − 1)}`, which is `sech(η)^{L² − 1}` at the bridge.
  - The Hecke law gives an SO(3) torus confined at `log 3q`.
- **On the tensor geometry** (§7), with no graph:
  - a fundamental band sets the tension, `σ₁ = log cosh(logLength/2)`;
  - the tension is superadditive up the ladder `q, q², q³, …`;
  - an Ihara cycle of length `m` weighs at most one plaquette at the bridge coupling of the scale `qᵐ`;
  - on OpenAI's regular scales `m = q^u`, a length-`u` cycle is one plaquette at `β*(m)`.

---

## 2. The objects

| symbol | meaning | in Lean |
|---|---|---|
| `θ` | class angle of an element of SU(2) (eigenvalues `e^{±iθ}`), `0 ≤ θ ≤ π` | |
| `χ_k(θ)` | spin-`k/2` character, `sin((k + 1)θ)/sin θ = U_k(cos θ)` | `su2Char` (`RH.BoostRotation`), `su2Char_eq_cu` |
| `U_k`, `U_k'` | Chebyshev polynomial of the second kind and its derivative, by their recursions | `cu`, `cv` (`RH.WilsonEdgeODE`) |
| `β` | one-link coupling; the class law is `e^{2β cos θ} sin²θ dθ / Z(β)` | `classWeight`, `classZ` (`RH.ClassGaugeBridge`) |
| `W_k(β)` | spin-`k/2` Wilson ratio `⟨χ_k⟩/(k + 1)` (classically `I_{k+1}(2β)/I₁(2β)`) | `decayRatio k β`; `decayRatio_eq` |
| `x = 2β`, `J_n(x)` | `J_n(x) = ∫₀^π e^{x cos θ} cos nθ dθ = π I_n(x)` | `bJ` (`RH.WilsonBessel`) |
| `q > 1`, `η` | Hecke degree `q + 1`; rapidity `η = ½ log q`, so `q + 1 = 2√q cosh η` | `rapidity`, `cosh_rapidity` |
| `B_k(η)` | boost character `Σ_j cosh((k − 2j)η) = U_k(cosh η) = sinh((k + 1)η)/sinh η` | `boostChar`, `cu_cosh` |
| `H_k(η)` | Hecke edge `(k + 1)/B_k(η)`: the edge eigenvalue of `T_{q^k}` over the vacuum's | `heckeEdge` (`RH.WilsonHecke`) |
| `β*(q)` | bridge coupling: the unique `β ≥ 0` with `W₁(β) = sech η` | `couplingStar`, `couplingStar_spec` |
| `a_k(λ)` | Hecke recursion `a₀ = 1`, `a₁ = λ`, `a_{k+2} = λ a_{k+1} − q a_k` (eigenvalue of `T_{q^k}`) | `heckeSeq`, `heckeMat` (`RH.GapSurvival`) |
| `p_m(λ)` | Ihara weight `αᵐ + βᵐ`, with `α + β = λ`, `αβ = q` | `ihPow` (`RH.BrandtLoops`) |
| `σ_k(β)` | Wilson string tension `−log W_k(β)` | `tension` (`RH.WilsonLoops`) |
| `τ_k(η)` | Hecke-edge tension `−log H_k(η)` | |

The matching at spin ½ is the hypothesis `r1 β = 1/cosh η`, where `r1 = W₁`. A Ramanujan mode of a Hecke operator at `q`
is an eigenvalue with `|λ| ≤ 2√q`. It is written `λ = 2√q cos θ` with `θ` its Satake angle.

---

## 3. One number, five readings

Write `s(q) = sech η = 2√q/(q + 1)`.

| reading | statement | Lean |
|---|---|---|
| gauge | `W₁(β*(q)) = s(q)` | `RH.ClassGaugeBridge.couplingStar_spec`; `RH.TensorLoops.wilson_one_couplingStar` |
| spectral | `s(q) = 2√q/(q + 1)`, the Ramanujan bound over the trivial eigenvalue `q + 1` | `RH.ClassGaugeBridge.sech_rapidity` |
| geometric | `s(q) = 2√(r₊r₋)/(r₊ + r₋)`, with `r₊ = q/2`, `r₋ = ½` the horizons of rung `q + 1` | `RH.TensorLoops.wilson_one_horizons` |
| class route | any rate `ρ` with `ρ² ≤ max(κ, a²)` has `ρ ≤ s(q)`, mass `−log ρ ≥ log cosh η` | `RH.HeckeGauge.rho_le_sech`, `log_cosh_le_mass` |
| Ihara | a Ramanujan mode's one-step weight over the vacuum's, `|λ|/(q + 1)`, is at most `s(q)` | `RH.TensorLoops.ihara_cusp_le_scale` at `m = 1` |

The class route's mass floor `log cosh η` is exactly the 2D Wilson fundamental tension at the bridge coupling,
`σ₁(β*(q)) = log((q + 1)/(2√q)) = log cosh η` (`RH.WilsonLoops.tension_one_couplingStar`). A fundamental band of
OpenAI's excess for `q`, which has log-length `2η`, fixes the same number: `σ₁(β*(q)) = log cosh(logLength/2)`
(`RH.TensorLoops.tension_band`).

---

## 4. Theorem A: Seth's chain at every spin

**Theorem A** (`RH.WilsonEdgeODE.wilson_sandwich`, `WilsonEdgeODE.lean:433`). *For `β > 0`, `η > 0` with
`W₁(β) = sech η`, and every `k ≥ 2`,*

    0 < W_k(β) < H_k(η) < W₁(β)ᵏ.

**Where each piece comes from.**

| piece | proved | Lean |
|---|---|---|
| `H_k < W₁ᵏ` | 2026-12-16 | `RH.WilsonHecke.edge_lt_decayRatio_one_pow` (`WilsonHecke.lean:218`) |
| `0 < W_k` | 2026-12-16 | `RH.WilsonBessel.decayRatio_pos` |
| `W₂ < H₂` | 2026-12-16, by a barrier on `G = m(4 − m²) − x(1 − m²)` | `RH.WilsonBessel.gW_pos`, `wilson_two_lt_edge` |
| `W_k < H_k`, `k ≥ 3` | 2026-12-19, Seth's route | `RH.WilsonEdgeODE.wilsonBelowEdgeFromThree` (`:418`) |

With the last piece the tree's open `Prop`s are theorems. `RH.WilsonBessel.WilsonBelowEdgeFromThree` is
`wilsonBelowEdgeFromThree`, and `RH.WilsonHecke.WilsonBelowEdge` is `wilsonBelowEdge` (through the door
`wilsonBelowEdge_of_fromThree`). The full chain then follows through `sandwich_of_wilsonBelowEdge`.

### 4.1 The proof, as built

Work along `x = 2β`. Let `m = J₂/J₁` (this is `W₁`, `RH.WilsonBessel.mR`), `c = 1/m` (this is `cosh η` at the
matching), `p = m'`, and

    H_k(x) = (k + 1)/U_k(c(x)),    Φ_k(x) = x^{k+1} (J₁ H_k − J_{k+1}).

Then `W_k < H_k` is `Φ_k > 0`.

**Step 1: the Chebyshev side** (`WilsonEdgeODE.lean:40–162`). `U_n` and `U_n'` are defined by their recursions, and
`U_n(cosh η) = B_n(η)` (`cu_cosh`). Three identities hold at every `c`:

    (n + 1) U_{n+1} = (n + 2) c U_n + (c² − 1) U_n'          (cu_K)
    c U_{n+1}' − U_n' = (n + 1) U_{n+1}                       (cv_J)
    U_{n+2}' = U_n' + 2(n + 2) U_{n+1}                         (cv_V)

On `c ≥ 1` we get `U_n ≥ 1` (`cu_ge_one`) and Seth's two bounds on `c U_n'/U_n`:

    n U_n ≤ c U_n'             (cu_L)     since  L_{n+2} = L_n + 2(n + 1) U_n,                       L_n = c U_n' − n U_n
    3c U_n' ≤ n(n + 2) U_n      (cu_U)     since  E_{n+2} = E_n + 2(n + 2)((n + 1)c U_{n+1} − (n + 2) U_n),  E_n = n(n + 2)U_n − 3cU_n'

The bracket in the second recursion is nonnegative (`cu_Q`, from `cu_K` and `cu_L`).

**Step 2: `p ≥ 0` without a variance integral** (`pX_nonneg`, `:190`). We have `m(x) = r1(x/2)`, and `r1` is strictly
increasing (`RH.ClassGaugeBridge.r1_strictMono`). The derivative of a monotone function is nonnegative (Mathlib
`HasDerivAt.nonneg_of_monotone`). With the Riccati equation `m' = 1 − m² − 3m/x` (`RH.WilsonBessel.hasDerivAt_mR`)
this gives `1 − m² − 3m/x ≥ 0`.

**Step 3: the derivative of `Φ`** (`hasDerivAt_phiX`, `:223`). From `J_n' = J_{n+1} + (n/x)J_n` and
`x(J_n − J_{n+2}) = 2(n + 1)J_{n+1}` (`RH.WilsonBessel.hasDerivAt_bJ`, `bJ_rec`):

    Φ_{n+1}' = x^{n+2} J₁ G_n + x Φ_n,     G_n = H_{n+1}' + ((n + 3)/x + m) H_{n+1} − H_n.

The integrating factor is `x^{n+2} J₁`. Its logarithmic derivative is `(n + 3)/x + m`, so no integral is needed.

**Step 4: `G_n ≥ 0`** (`gX_nonneg`, `:255`). Substitute `1/x = (c² − 1 − pc²)/(3c)` and write `U = U_{n+1}(c)`. Then

    G_n = (n + 2) p c (3c U' − (n + 3) U)/(3U²) + (c² − 1)(n(n + 2) U_n − 3c U_n')/(3c U U_n),

using `cu_K` for the second numerator. The first term is `≥ 0` by `cu_L` at `n + 1` (since `p ≥ 0`). The second is
`≥ 0` by `cu_U` at `n`.

**Step 5: positivity** (`phiX_pos`, `:393`). The pieces:
- `Φ₂ > 0` is `W₂ < H₂`, which is the tree's `gW_pos` written in `x` (`phiX_two_pos`).
- `Φ_k → 0` at `0⁺`, because `|Φ_k| ≤ x^{k+1}((k + 1)|J₁| + |J_{k+1}|)` (`tendsto_phiX`).
- A function with a positive derivative on `(0, ∞)` and limit `0` at `0⁺` is positive there (`pos_of_deriv_pos`).

By induction, `Φ_{k+1}' ≥ x Φ_k > 0`, so every `Φ_k` with `k ≥ 2` is positive.

**Where this departs from Seth's page 2.**
- He bounds `c U_m'/U_m` through the roots `cos(jπ/(m + 1))`; here both bounds are two-step inductions on the recursion.
- He takes `r' = Var z > 0`; here only `r' ≥ 0` is needed, because the strictness comes from `Φ₂ > 0`, and it comes
  from monotonicity.
- He writes `H_k` through `η = arcosh(1/r)`; here it is written in `c = 1/m`, so no inverse hyperbolic function appears.
- The limit at `0⁺` uses a bound on `H_k`, not on `W_k`.

### 4.2 At the bridge coupling

**Corollary** (`wilson_lt_edge_couplingStar`, `:439`). *For `q > 1` and `k ≥ 2`,*

    W_k(β*(q)) < a_k(2√q)/a_k(q + 1) < W₁(β*(q))ᵏ.

The middle term is the Ramanujan edge eigenvalue of `T_{q^k}` over the vacuum's. Receipt `2026-12-14_hecke_angle_law`
recorded "negative beyond spin ½": the Wilson law at `β*(q)` does not match the Hecke edge past spin ½. Now the sign
is a theorem: the gauge side lies strictly below the edge at every spin from 1 on.

---

## 5. Theorem B: Wilson loops of class laws

### 5.1 The character product formula

**Theorem** (`RH.WilsonLoops.conjAvg_cu`, `WilsonLoops.lean:90`). *For all `α, β` and every `k`,*

    ½ ∫₋₁¹ U_k(cos α cos β − t sin α sin β) dt = U_k(cos α) U_k(cos β)/(k + 1).

*Proof.* When `sin α sin β ≠ 0`, substitute `t = (cos α cos β − cos γ)/(sin α sin β)`. This maps
`γ ∈ [α − β, α + β]` onto `[−1, 1]`. Use `U_k(cos γ) sin γ = sin((k + 1)γ)` (`cu_cos_mul_sin`), integrate the sine, and
apply `cos(u − v) − cos(u + v) = 2 sin u sin v`. When `sin α sin β = 0`, the integrand is constant. Then the parity
`U_k(−c) = (−1)ᵏ U_k(c)` and `U_k(1) = k + 1` (`cu_neg`, `cu_at_one`) finish it.

For SU(2), the left side is `⟨χ_k(x u y u⁻¹)⟩_u`, with `x` of angle `α`, `y` of angle `β` and `u` Haar. The reason is
Archimedes' theorem: `cos γ = cos α cos β − t sin α sin β` with `t` uniform on `[−1, 1]`. The formula is the classical
`∫ χ(x u y u⁻¹) du = χ(x)χ(y)/dim`. In the Lean, the conjugation average `conjAvg` is the definition, and the link to
Haar measure is not proved (§11).

### 5.2 Class laws compose, and the ratio multiplies

A `ClassLaw` is an expectation `E` on functions of the class angle, linear in scalars. Two laws compose by the
conjugation average (`ClassLaw.conv`):

    E_{L⋆M}(g) = E_L[α ↦ E_M[β ↦ ½∫₋₁¹ g(arccos(cos α cos β − t sin α sin β)) dt]].

The spin ratio `ratio L k = E_L[χ_k]/(k + 1)` is multiplicative, `ratio (L⋆M) k = ratio L k · ratio M k`
(`ratio_conv`, `:180`). So the `(n + 1)`-fold composition has ratio `ratioⁿ⁺¹` (`ratio_pow`, `:214`). This is the area
law. In 2D lattice gauge theory after axial gauge fixing, a planar Wilson loop is the ordered product of the independent
plaquette variables it encloses. ym_gap's 2D torus takes the same step as its definition (§8, §11).

### 5.3 The Wilson law

For the one-link law `e^{2β cos θ} sin²θ dθ/Z(β)` (`wilsonLaw`), the spin ratio is exactly the decay ratio,
`ratio = W_k(β)` (`wilsonLaw_ratio`). So:

- **Area law** (`wilson_area_law`): the `(n + 1)`-fold composition has ratio `W_k(β)^{n+1}`. Equivalently
  (`wilson_area_law_exp`) it is `exp(−σ_k(β)·A)` with `A = n + 1` and string tension `σ_k(β) = −log W_k(β)`.
- **At the bridge** (`tension_one_couplingStar`, `:254`): `σ₁(β*(q)) = log((q + 1)/(2√q)) = log cosh η`. That is the log
  of the trivial eigenvalue over the Ramanujan bound.
- **The Hecke edge between the strings** (`tension_between`, `:263`). At every coupling matched at spin ½ and every
  `k ≥ 2`,

      k σ₁ < τ_k < σ_k,     τ_k = −log H_k.

  This is Theorem A after taking logarithms: the Hecke edge's tension lies strictly between `k` fundamental strings and
  the spin-`k/2` string.

### 5.4 The Hecke angle law's own loops

The Hecke angle law of the `(q + 1)`-regular tree (Kesten–McKay, Serre's `p`-adic Plancherel measure;
`RH.HeckeAngleLaw.plancherel`) is also a class law (`heckeLaw`).

- Its ratio is `e^{−kη}/(k + 1)` at even `k` and `0` at odd `k` (`heckeLaw_ratio`, from `plancherel_moment`).
- **Fundamental loops vanish** at every area (`hecke_fundamental_loop`). The law is blind to the centre: it is an SO(3)
  theory.
- **Adjoint loops decay at `log 3q` per plaquette** (`hecke_adjoint_area_law`): ratio `(1/(3q))^{n+1}`. This is the
  tension of the 2D strip gap in `RH.HeckeGauge.strip_gap` (`L log 3q`), now read as a Wilson-loop area law.

### 5.5 The tensions at four primes

`W_k` and `H_k` at `β*(q)` are from receipt `2026-12-14_hecke_angle_law` (`RESULTS.md`, 40-digit runs; six digits
shown). The tensions are their negative logarithms. `σ₁` and `log 3q` are closed forms.

| q | β*(q) | W₁ = sech η | σ₁ | 2σ₁ | τ₂ | σ₂ | 6σ₁ | τ₆ | σ₆ | Hecke adjoint `log 3q` |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | 12.98257 | 0.942809 | 0.0589 | 0.1178 | 0.1542 | 0.1569 | 0.3533 | 0.8188 | 0.9366 | 1.7918 |
| 3 | 5.45638 | 0.866025 | 0.1438 | 0.2877 | 0.3677 | 0.3819 | 0.8630 | 1.7549 | 2.2214 | 2.1972 |
| 5 | 2.78014 | 0.745356 | 0.2939 | 0.5878 | 0.7259 | 0.7683 | 1.7634 | 3.1055 | 4.1563 | 2.7081 |
| 7 | 2.02329 | 0.661438 | 0.4133 | 0.8267 | 0.9985 | 1.0608 | 2.4800 | 4.0460 | 5.4146 | 3.0445 |

Every row shows `kσ₁ < τ_k < σ_k` at `k = 2` and `k = 6`, as Theorem B requires. At `q = 2`, `k = 2` the three are close
(0.1178, 0.1542, 0.1569).

**Weak coupling (not in Lean).** `W_k` and `H_k` both expand as `1 − k(k + 2)η²/6 + O(η⁴)` (receipt
`2026-12-14_hecke_angle_law`). They differ first at `η⁴`, by `−k(k + 2)(k − 1)(k + 3)/180`. Receipt
`2026-12-16_wilson_hecke` derives that coefficient formally from the Bessel asymptotic series. Since `σ₁ ≈ η²/2`, both ratios `σ_k/σ₁` and `τ_k/σ₁` tend to `k(k + 2)/3` as `q → 1`.
That is the SU(2) Casimir ratio `C(k/2)/C(½)`. So the Hecke edge reproduces Casimir scaling of the string tensions at
leading order, and Theorem A fixes the sign of the first correction.

---

## 6. Theorem C: the Brandt graph's Hecke operators are Wilson-loop characters

Let `T` be a Hecke matrix at `q`, and let `T_{q^k} = heckeMat q T k` (`RH.GapSurvival`, `GapSurvival.lean:736`):
`P₀ = 1`, `P₁ = T`, `P_{k+2} = T P_{k+1} − q P_k`.

### 6.1 Satake angles

- **The recursion is Chebyshev's, scaled** (`RH.BrandtLoops.heckeSeq_satake`, `BrandtLoops.lean:44`):
  `a_k(2√q c) = q^{k/2} U_k(c)`. On an eigenvector, `T v = λ v` gives `T_{q^k} v = a_k(λ) v`
  (`heckeMat_mulVec_eigen`, `:56`).
- **So `T_{q^k}` acts on a Satake eigenvector by `q^{k/2} χ_k(θ)`**, the spin-`k/2` character of the Satake angle. This
  is the same character whose ratio the Wilson loops of §5 multiply.
- **Vacuum** (`heckeSeq_vacuum`): `a_k(q + 1) = q^{k/2} B_k(η)`.
- **Ramanujan edge** (`heckeSeq_edge`): `a_k(2√q) = q^{k/2}(k + 1)`.

### 6.2 Cusp modes against the Wilson string

- **The edge bounds every cusp mode** (`cusp_over_vacuum`, `:112`). If `|λ| ≤ 2√q` then
  `|a_k(λ)|/a_k(q + 1) ≤ H_k(η)`, because `|U_k(c)| ≤ k + 1` on `|c| ≤ 1` (`abs_cu_le`). The edge attains it
  (`edge_over_vacuum`).
- **Below the Wilson fundamental area law at `β*(q)`** (`cusp_below_wilson`, `:134`). For `k ≥ 2`:
  `|a_k(λ)|/a_k(q + 1) ≤ H_k < W₁(β*)ᵏ`.
- **The spin-`k/2` Wilson loop is strictly below the edge** (`wilson_below_edge_brandt`): `W_k(β*) < a_k(2√q)/a_k(q + 1)`.

At the matched coupling, then, the Hecke operators of a Ramanujan graph are bracketed by 2D SU(2) Wilson loops. The
spin-`k/2` loop sits below the edge, the edge bounds every cusp mode, and all of it sits below `k` fundamental loops.

### 6.3 Ihara's cycle weights, per mode

Ihara–Bass writes the zeta function of a `(q + 1)`-regular graph through `det(1 − uA + qu²·1)`
(`RH.IharaKM.extended_ihara_regular_vendored`). Over the adjacency spectrum that determinant is the product of the
factors `1 − λu + qu²`. The cycle expansion writes the same zeta function as a sum of Wilson loops over closed reduced
paths (`RH.IharaKM.trace_W_pow_vendored`). Per mode:

- **The factor** (`ihara_factor`): `1 − λu + qu² = (1 − αu)(1 − βu)` with `α + β = λ`, `αβ = q`. Its cycle weight at
  length `m` is `p_m = αᵐ + βᵐ` (`ihPow`, `ihPow_roots`).
- **In Hecke terms** (`ihPow_eq_hecke`): `p_{m+2} = a_{m+2} − q a_m`.
- **Values:** `qᵐ + 1` on the vacuum (`ihPow_vacuum`), and `2q^{m/2} cos mθ` on a Satake mode (`ihPow_cos`). So the
  cycle weight is the first-kind character `2 cos mθ`, while the Hecke operator carries the second-kind character
  `U_m(cos θ)`.
- **Every cusp weight sits under the Wilson string** (`ihara_cusp_le_wilson`, `:234`). For `|λ| ≤ 2√q`,
  `|p_m(λ)|/p_m(q + 1) ≤ 2q^{m/2}/(qᵐ + 1) = sech(mη) ≤ sech(η)ᵐ = W₁(β*)ᵐ`. The middle inequality is
  `cosh(mη) ≥ cosh(η)ᵐ` (`cosh_pow_le`).

### 6.4 At level 167

`RH.EsTower.L167data.B 2` is the Brandt matrix `B₂(167)` (15 × 15, rows summing to 3). Its Ramanujan bound for cusp
eigenvectors is `L167_ramanujan_abs_vendored` (`EsTower.lean:699`).

- **Vacuum** (`brandt167_vacuum`, `:263`): every row of `T_{2^k}` sums to `a_k(3)`.
- **Every cusp eigenvector** (`brandt167_cusp`, `:273`; `brandt167_ihara`, `:282`): `v ≠ 0` with `m · v = 0` and
  `B v = λ v`. Then `T_{2^k} v = a_k(λ) v`, `|a_k(λ)|/a_k(3) < W₁(β*(2))ᵏ` for `k ≥ 2`, and
  `|p_m(λ)|/p_m(3) ≤ W₁(β*(2))ᵐ`.
- The record's trace `Tr T_{2^6}(B₂(167)) = 144 = 127 + 17` (`RH.GapSurvival.trace_p6_two`, `alpha_backbone_split`)
  splits as the vacuum `a₆(3) = 127` plus the cusp `17`. The bound above gives each of the 14 cusp modes
  `|a₆(λ)| ≤ 2³·7 = 56`.

---

## 7. Theorem D: on the tensor geometry

The theorems of §6 need of a Hecke matrix only `|λ| ≤ 2√q`. `B₂(167)` was one instance. `RH.TensorLoops` states the
same join on the objects of `RH.TensorPhysics` and OpenAI's ERH machinery (`Primes.Band`, `Primes.Scale`, and the Kerr
rungs of `RH.OpenAIERH.Tensor`), with no graph.

- **Horizons** (`wilson_one_horizons`, `TensorLoops.lean:46`). At rung `q + 1` (mass `(q + 1)/4`, spin `√q/2`, horizons
  `r₊ = q/2`, `r₋ = ½` by `rung_horizons`), `W₁(β*(q)) = 2√(r₊r₋)/(r₊ + r₋)`. The bridge ratio is the geometric over
  the arithmetic mean of the horizons. Equivalently, `σ₁ = log cosh(½ log(r₊/r₋))`.
- **Band** (`tension_band`, `:63`). For a fundamental band `B` for `q` (`B.logLength = log q`,
  `RH.TensorPhysics.band_logLength`), `σ₁(β*(q)) = log cosh(B.logLength/2)`.
- **Up the ladder** (`wilson_one_pow_scale`, `wilson_scale_le_pow`, `tension_scale_ge`, `:71–82`). At the scale `qᵐ` the
  bridge ratio is `sech(mη) ≤ W₁(β*(q))ᵐ`. So the tension is superadditive in rungs:
  `m σ₁(β*(q)) ≤ σ₁(β*(qᵐ))`.
- **A cycle of length `m` is one plaquette at the scale `qᵐ`** (`ihara_cusp_le_scale`, `:93`). For every Ramanujan mode
  at `q`, `|p_m(λ)|/p_m(q + 1) ≤ W₁(β*(qᵐ))`. This is sharper than §6.3: it is one plaquette at the coupling matched to
  `qᵐ`, rather than `m` plaquettes at the coupling matched to `q`.
- **OpenAI's regular scales** (`ihara_cusp_le_scale_wilson`, `tension_scale`, `:128–135`). A regular scale has
  `m = q^u` with `m = b^J`, `b ≥ 2`. So `m > 1`, `q > 1` and `u ≥ 1` (`Scale.one_lt_m`, `one_lt_q`, `one_le_u`).
  - The length-`u` Ihara weight of a Ramanujan mode is at most one plaquette at `β*(m)`.
  - The scale's tension is `log cosh(uη)`, `u` rungs up (through `RH.TensorPhysics.scale_rapidity`).

---

## 8. Theorem E: the 2D torus

**The model** (`YangMills.TorusTwoD`, ym_gap `YMGap/TorusTwoD.lean` @ `8fa5111551`). It was moved into the tree
unchanged as `TorusTwoD.lean`; it compiles at our pin with no edits, and its 27 theorems are std. It is two-dimensional
SU(2) lattice gauge theory on an `L × T` torus. The partition function is Migdal's character expansion
`Z(A) = Σ_j a_j^A`, with weights `a₀ = 1`, `0 ≤ a_j ≤ q < 1` for `j ≥ 1`, and `Σ a_j < ∞` (`Weights`). ym_gap cites the
expansion rather than proving it.

On any such weights ym_gap proves:
- `Z = 1 + s` and `s(A) ≤ q^{A−1} s(1)`;
- the chessboard `Z(2A) ≤ Z(A)²`;
- exact space–time exchange;
- a vacuum term tending to `0`;
- the time defect at the torus's own period, `P(L) ≤ 2 q^{L²−1} s(1)`, a rate in the area;
- exact compression `a_j ↦ a_j⁴`, with `P` of the compressed torus at side `L` equal to `P` at side `2L`;
- heat-kernel weights `e^{−(c/4)n(n+2)}`, whose rate is the first eigenvalue of the Laplacian on `S³`.

**Theorem E** (`RH.WilsonTorus`, `WilsonTorus.lean`, 14 theorems).

- **Every positive coupling is matched** (`matched`, `:63`): `W₁(β) = sech η` for some `η > 0`, since `cosh` is onto
  `(1, ∞)` (`exists_cosh_eq`). So Seth's chain gives `W_j ≤ W₁ʲ` at every `β > 0` (`wilson_le_pow`, `:80`).
- **The Wilson torus** (`wilsonWeights`, `:92`). The weights `a_j = W_j(β)`, `q = W₁(β)` satisfy `Weights`:
  - `W₀ = 1`;
  - `W_j > 0`;
  - `W_{j+1} ≤ W₁ < 1`;
  - summability, by comparison with `W₁ʲ`.

  For the Wilson action these are exactly Migdal's weights, since `a_j = c_j/(d_j c₀)` is `⟨χ_j⟩/(j + 1)` under the
  one-link law.
- **The torus is a sum of Wilson loops** (`wilson_Z_eq_loops`, `:108`): `Z(n + 1) = Σ_j ratio_j` of the `(n + 1)`-fold
  composition of §5.
- **Compression is composition** (`wilson_compress_a`, `wilson_compressN_a`, `:114–127`). After `k` compressions the
  weights are the ratios of the `4ᵏ`-fold composition. ym_gap's compression door in 2D is our area law.
- **Confinement at the string tension** (`wilson_torus_P_le`, `:134`): `P(L) ≤ 2 e^{−σ₁(β)(L² − 1)} s(1)`. At the bridge
  coupling (`wilson_torus_P_couplingStar`, `:146`) this is `2 sech(η)^{L² − 1} s(1)`. The rate per unit area is
  `σ₁(β*(q)) = log cosh η`, the class route's mass floor of §3.
- **The Hecke torus** (`heckeWeights`, `hecke_torus_P_le`, `hecke_Z_eq_loops`, `:163–216`). The Hecke angle law gives
  weights `e^{−jη}/(j + 1)` at even `j` and `0` at odd `j`: an SO(3) torus with `q = 1/(3q)`. Its time defect falls at
  `log 3q` per unit area, the rate of `RH.HeckeGauge.strip_gap`.

**Reading (not in Lean).** The heat-kernel weights are Casimir weights, `n(n + 2)`. The Wilson weights at weak coupling
expand as `1 − k(k + 2)η²/6` (§5.5), so to leading order the Wilson torus near the bridge is the heat-kernel torus with
`c/4 = η²/6`. They differ from `η⁴` on, with the sign fixed by Theorem A.

---

## 9. How the pieces fit

    Seth's Wilson-Hecke note, p. 2 (ODE comparison)
        │  rebuilt on bJ, cu, cv, r1_strictMono, gW_pos
        ▼
    RH.WilsonEdgeODE ── wilsonBelowEdgeFromThree ──► RH.WilsonBessel.WilsonBelowEdgeFromThree   (was open)
        │                wilsonBelowEdge ───────────► RH.WilsonHecke.WilsonBelowEdge             (was open)
        │                wilson_sandwich: 0 < W_k < H_k < W₁ᵏ
        ▼
    RH.WilsonLoops ── character product formula ─► area law W_k^A, tension σ_k = −log W_k
        │               kσ₁ < τ_k < σ_k;  σ₁(β*) = log cosh η;  Hecke law: odd 0, adjoint log 3q
        ▼
    RH.BrandtLoops ── T_{q^k} = q^{k/2} χ_k(θ) on Satake modes (RH.GapSurvival.heckeMat)
        │               cusp ≤ H_k < W₁(β*)ᵏ;  Ihara p_m: cusp ≤ sech(mη) ≤ W₁(β*)ᵐ;  B₂(167) instance
        ▼
    RH.TensorLoops ── horizons GM/AM;  band tension;  superadditive up the ladder;
                      length-m cycle = one plaquette at β*(qᵐ);  OpenAI's regular scales

    YangMills.TorusTwoD (ym_gap) ── Z(A) = Σ a_jᴬ;  P(L) ≤ 2 q^{L²−1} s(1);  compression a_j ↦ a_j⁴
        ▲
    RH.WilsonTorus ── a_j = W_j(β) (axioms from the chain);  Z = Σ Wilson loops;  compression = 4 plaquettes;
                      P(L) ≤ 2 e^{−σ₁(L²−1)} s(1), sech(η)^{L²−1} at β*;  Hecke torus at log 3q

The tree theorems used and not proved here:

| theorem | location |
|---|---|
| `r1_strictMono`, `couplingStar_spec`, `sech_rapidity` | `RH.ClassGaugeBridge` |
| `decayRatio_eq`, `hasDerivAt_bJ`, `bJ_rec`, `hasDerivAt_mR`, `gW_pos` | `RH.WilsonBessel` |
| `edge_lt_decayRatio_one_pow`, `sandwich_of_wilsonBelowEdge` | `RH.WilsonHecke` |
| `plancherel_moment`, `edge_ratio` | `RH.HeckeAngleLaw` |
| `heckeMat`, `heckeSeq`, `heckeMat_rowsum`, `heckePow_eq_heckeSeq` | `RH.GapSurvival` |
| `L167_ramanujan_abs_vendored` | `RH.EsTower` |
| `band_logLength`, `scale_rapidity` | `RH.TensorPhysics` |
| `rung_horizons` | `RH.OpenAIERH.Tensor` |
| `cosh_rapidity`, `rapidity_pow`, `boostChar_*`, `su2Char_*` | `RH.BoostRotation` |

---

## 10. Why it matters for the aim

Three ladders appear here: the SU(2) characters `χ_k`, the Hecke operators `T_{q^k}`, and Ihara's closed cycles.
These modules put them on one scale. All three are governed by one rapidity `η = ½ log q` and one number
`sech η = 2√q/(q + 1)`. The gauge side's ratio, the spectral side's Ramanujan-to-vacuum ratio, the Kerr rung's
horizon means and the class route's rate cap are all equal to it (§3). Beyond spin ½ the gauge and Hecke sides split,
with a sign fixed by Theorem A, and the Hecke edge's tension sits strictly between two Wilson strings. On the tensor
geometry the Ihara cycles of length `m` become single plaquettes at the scale `qᵐ`, and the string tension is
superadditive up the ladder.

None of this is on a route to the Riemann Hypothesis in `dag/ROUTES.md`. These are joins between the record's gauge,
Hecke, Ihara and tensor objects, filed as joins in `dag/backlog.tsv`.

---

## 11. What is not proved

1. **The conjugation average is a definition.** That `½∫₋₁¹ f(cos α cos β − t sin α sin β) dt` is the angle law of
   `x u y u⁻¹` for Haar `u` (Archimedes on the 2-sphere) is not in Lean. The tree has no Haar measure on SU(2) matrices.
2. **The 2D lattice step.** The 2D torus is in the tree (ym_gap's `TorusTwoD`, §8), and the Wilson and Hecke laws
   carry it. What neither file proves is the passage from the lattice measure to Migdal's expansion. ym_gap cites it;
   here the conjugation average is the definition. That passage is what makes a planar loop in axial gauge the
   product of independent plaquettes. Seth's branch states the 2D cylinder gap and twist decay with a concrete SU(2)
   Haar measure (`YMCentre/Toy2D/Gap.lean`, `CentreDecay.lean`, a 37-module closure). Their headers mark them pending
   review; only those headers were read here, and none of it was built. That closure is the place the expansion could
   be rebuilt on our objects.
3. **The cycle expansion on the Brandt graph itself.** The Ihara join is made per mode, through the factor
   `1 − λu + qu²`. `RH.IharaKM.trace_W_pow_vendored` is not applied to the Brandt multigraph: `B₂(167)` carries Eichler
   weights and has never been made an `IharaKM.Graph`. Going from `extended_ihara_regular_vendored` to a product over
   the spectrum also needs an eigen-decomposition that is not formalised.
4. **Ramanujan at every level is not imported.** `RH.FLTRamanujan.Levels.ramanujan_every_level` lives in an intake
   build (`intake/raw/plans_2026-11-19/flt_ramanujan/`). The theorems of §6–§7 take `|λ| ≤ 2√q` as a hypothesis, and
   167 is the one level where they are discharged in the tree.
5. **Weak coupling is not in Lean.** The `η⁴` coefficient and the Casimir limit of §5.5 come from the receipt's formal
   asymptotic derivation, not from Lean.
6. **Nothing about four dimensions.** No statement here concerns 4D Yang–Mills or a mass gap. ym_gap's hypotheses toward
   `JointExistenceWithGap` are untouched. Seth's seven Track A notes (4D, pinned slab) leave their large-`β` tail open by
   their own statement.
7. **Novelty.** Whether `W_k < H_k`, that is
   `I_{k+1}(x)/I₁(x) < (k + 1) sinh η/sinh((k + 1)η)` at `cosh η = I₁(x)/I₂(x)`, is already in the Bessel-ratio
   literature was not checked.

---

## 12. Provenance

- **Seth's notes.** Eight distinct PDFs of 15 December 2026 (a ninth file was a byte-identical duplicate). They are in
  `intake/raw/plans_2026-12-18/seth_wilson_notes/pdf/`. `READING.md` lists every numbered equation with its status, and
  `check_seth_notes.py` checks the checkable formulas (41 checks, all pass, in `check_seth_notes.out`).
  - *Wilson-Hecke* is the note about rh-lean, answering receipt `2026-12-14_hecke_angle_law`.
  - The other seven are his 4D SU(2) Yang–Mills programme. They give small-coupling bounds (`|β| < π/16`), obstructions
    to four proof methods at large `β`, and an open large-`β` tail.
- **His repository.** `seth-schultz/lattice-collab` was read through the GitHub API, not cloned.
  - `yang-mills` @ `a85548f47b` (15 Dec) is on our pin, and its 2D pieces are as in §11.2.
  - `seth-gh-2026-10-31` @ `52a8527966` (21 Nov, V320, "model world") has, by its own review, nothing about zeta or RH.
  - Files read are in `ym_branch_a85548f47b/`.
- **Commits.**
  - `fac1ac554`: `RH.WilsonEdgeODE`; `WilsonBelowEdge` closed; two docstrings corrected.
  - `a44c8f3be`: `RH.WilsonLoops`.
  - `0208aa306`: `RH.BrandtLoops`.
  - `b904cce7e`: `RH.TensorLoops`.
  - `18c989c74`: this write-up.
  - The commit after it adds §8: ym_gap's `TorusTwoD` moved in and `RH.WilsonTorus`.
- **Filed in.** `dag/STATE.md` (rows `plans_2026-12-18/seth_wilson_notes/`, `plans_2026-12-16/wilson_bessel/`,
  `plans_2026-12-16/wilson_hecke/`, `plans_2026-12-14/hecke_angle_law/`, `plans_2026-12-14/tensor_physics/`) and
  `dag/backlog.tsv` (one row per module).

---

## Appendix: the theorems by module

**`RH.WilsonEdgeODE`** (`WilsonEdgeODE.lean`)

| line | theorem | statement |
|---|---|---|
| 60 | `hasDerivAt_cu` | `cu n` has derivative `cv n` |
| 75 | `cu_cosh` | `U_n(cosh η) = B_n(η)` |
| 81 | `cu_ge_one` | `1 ≤ U_n ≤ U_{n+1}` on `c ≥ 1` |
| 90 | `cu_K` | `(n + 1)U_{n+1} = (n + 2)cU_n + (c² − 1)U_n'` |
| 104, 115 | `cv_J`, `cv_V` | `cU_{n+1}' − U_n' = (n + 1)U_{n+1}`; `U_{n+2}' = U_n' + 2(n + 2)U_{n+1}` |
| 121 | `cu_L` | `n U_n ≤ c U_n'` on `c ≥ 1` |
| 132 | `cu_Q` | `(n + 2)U_n ≤ (n + 1)cU_{n+1}` on `c ≥ 1` |
| 150 | `cu_U` | `3cU_n' ≤ n(n + 2)U_n` on `c ≥ 1` |
| 190 | `pX_nonneg` | `m' = 1 − m² − 3m/x ≥ 0` |
| 223 | `hasDerivAt_phiX` | `Φ_{n+1}' = x^{n+2}J₁G_n + xΦ_n` |
| 255 | `gX_nonneg` | `G_n ≥ 0` |
| 315 | `tendsto_phiX` | `Φ_k → 0` at `0⁺` |
| 338 | `pos_of_deriv_pos` | positive derivative on `(0, ∞)` and limit `0` at `0⁺` give positivity |
| 356, 393 | `phiX_two_pos`, `phiX_pos` | `Φ_k > 0`, `k ≥ 2` |
| 406 | `wilson_lt_hX` | `J_{k+1}/J₁ < (k + 1)/U_k(c(x))`, `k ≥ 2` |
| 418, 430 | `wilsonBelowEdgeFromThree`, `wilsonBelowEdge` | the open `Prop`s, proved |
| 433 | `wilson_sandwich` | `0 < W_k < H_k < W₁ᵏ` |
| 439 | `wilson_lt_edge_couplingStar` | `W_k(β*) < a_k(2√q)/a_k(q + 1) < W₁(β*)ᵏ` |

**`RH.WilsonLoops`** (`WilsonLoops.lean`)

| line | theorem | statement |
|---|---|---|
| 41 | `su2Char_eq_cu` | `χ_k(θ) = U_k(cos θ)` |
| 90 | `conjAvg_cu` | the character product formula |
| 180, 214 | `ClassLaw.ratio_conv`, `ratio_pow` | the ratio is multiplicative; the area law |
| 232, 238, 245 | `wilsonLaw_ratio`, `wilson_area_law`, `wilson_area_law_exp` | ratio `W_k`; `W_k^{n+1}`; `exp(−σ_k A)` |
| 254 | `tension_one_couplingStar` | `σ₁(β*(q)) = log((q + 1)/(2√q))` |
| 263 | `tension_between` | `kσ₁ < τ_k < σ_k` |
| 285–302 | `heckeLaw_ratio`, `hecke_area_law`, `hecke_fundamental_loop`, `hecke_adjoint_area_law` | the Hecke law's loops |

**`RH.BrandtLoops`** (`BrandtLoops.lean`)

| line | theorem | statement |
|---|---|---|
| 44, 56 | `heckeSeq_satake`, `heckeMat_mulVec_eigen` | `a_k(2√qc) = q^{k/2}U_k(c)`; `T_{q^k}v = a_k(λ)v` |
| 78, 86 | `heckeSeq_vacuum`, `heckeSeq_edge` | `q^{k/2}B_k(η)`; `q^{k/2}(k + 1)` |
| 90, 101 | `abs_cu_le`, `abs_heckeSeq_le` | `|U_k| ≤ k + 1`; `|a_k(λ)| ≤ q^{k/2}(k + 1)` |
| 112, 125 | `cusp_over_vacuum`, `edge_over_vacuum` | cusp/vacuum `≤ H_k`, with equality at the edge |
| 134, 140 | `cusp_below_wilson`, `wilson_below_edge_brandt` | `< W₁(β*)ᵏ`; `W_k(β*) <` the edge |
| 150–209 | `ihara_factor`, `ihPow_roots`, `ihPow_eq_hecke`, `ihPow_vacuum`, `ihPow_cos`, `abs_ihPow_le` | the per-mode Ihara weights |
| 222, 234 | `cosh_pow_le`, `ihara_cusp_le_wilson` | `cosh(η)ᵐ ≤ cosh(mη)`; cusp weight `≤ W₁(β*)ᵐ` |
| 263–282 | `brandt167_vacuum`, `brandt167_cusp`, `brandt167_ihara` | level 167 |

**`RH.TensorLoops`** (`TensorLoops.lean`)

| line | theorem | statement |
|---|---|---|
| 42, 46 | `wilson_one_couplingStar`, `wilson_one_horizons` | `W₁(β*) = sech η = 2√(r₊r₋)/(r₊ + r₋)` |
| 63 | `tension_band` | `σ₁ = log cosh(logLength/2)` |
| 71, 76, 82 | `wilson_one_pow_scale`, `wilson_scale_le_pow`, `tension_scale_ge` | the ladder `qᵐ` |
| 93 | `ihara_cusp_le_scale` | length-`m` cycle `≤` one plaquette at `β*(qᵐ)` |
| 105–135 | `Scale.one_lt_m`, `one_lt_q`, `one_le_u`, `ihara_cusp_le_scale_wilson`, `tension_scale` | OpenAI's regular scales |

**`RH.WilsonTorus`** (`WilsonTorus.lean`), on ym_gap's `YangMills.TorusTwoD` (`TorusTwoD.lean`, 27 theorems, unchanged)

| line | theorem | statement |
|---|---|---|
| 49, 63 | `exists_cosh_eq`, `matched` | `cosh` onto `(1, ∞)`; every `β > 0` is matched at spin ½ |
| 80 | `wilson_le_pow` | `W_j ≤ W₁ʲ` at every `β > 0` |
| 92 | `wilsonWeights` | Migdal's weights `a_j = W_j(β)` (a definition) |
| 108 | `wilson_Z_eq_loops` | `Z(n + 1) = Σ_j` ratio of the `(n + 1)`-fold composition |
| 114, 127 | `wilson_compress_a`, `wilson_compressN_a` | `k` compressions are the `4ᵏ`-fold composition |
| 134, 146 | `wilson_torus_P_le`, `wilson_torus_P_couplingStar` | `P(L) ≤ 2e^{−σ₁(L²−1)}s(1)`; `2 sech(η)^{L²−1}s(1)` at `β*` |
| 163–216 | `heckeWeights`, `hecke_torus_P_le`, `hecke_Z_eq_loops` | the Hecke SO(3) torus, rate `log 3q` |
