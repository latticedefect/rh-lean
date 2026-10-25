# OpenAI's quasi-Riemann theorem: what fixes 7/8, how far it moves, and where the thesis fits

Date: 2026-10-19

## Result

OpenAI's `openai/math` release (commit `1581d4cbd`, catalog entry 003) proves that ζ and every Dirichlet L-function are zero-free in Re s > 7/8. The Lean proof builds here and depends only on `propext`, `Classical.choice` and `Quot.sound`. It is not RH.

1. In their argument the boundary is σ₀ = 11/12 − ℓ/4, where 11/12 is their first stage and ℓ = 1/6 is the total length of the selected prime slots.
2. ℓ is capped at 1/6 by the high-side row count: how many twisted L-functions in their sextic family can have a zero at a given real part. The low estimate has room to spare.
3. Even with row counts at full density-hypothesis strength, R = 1 − δ = 2(1 − a), the same architecture stops near **0.867 (≈ 13/15)**. Three constraints fail together there.
4. So bits fed into this architecture can move 7/8 by at most about 0.008. Getting near ½ needs a different probe, which means changing the symmetry the probe is built on.

The θ-parametric slot is built in OpenAI's Lean (`OAI/Bridge/Socket.lean`, branch `thesis-bridge` of the local clone). OpenAI's criterion is checked to be its θ = 7/8 case.

## 1. Verification done

- Clone: `new-physics/openai-math` (excluded from this repo via `.git/info/exclude`), Lean 4.34.1, Mathlib `d13f23b7`.
- `lake build OAI.NumberTheory.DirichletL.Nonvanishing`: 7,061 jobs, 0 errors, 36 min on the M5 Pro.
- [`review_checks_2026-10-19/openai_quasi_rh/QuasiRiemannCheck.lean`](review_checks_2026-10-19/openai_quasi_rh/QuasiRiemannCheck.lean) restates the two comparator challenges verbatim and closes them with OpenAI's theorems:
  - `riemannZeta s ≠ 0` for 7/8 < Re s;
  - `DirichletCharacter.LFunction χ s ≠ 0` for 7/8 < Re s, except χ = 1, s = 1.

  Both depend only on `[propext, Classical.choice, Quot.sound]`.
- An import scan of the theorem's 2,924 OAI modules found no `sorry`, `admit` or `axiom` outside comments.
- Not done: the paper's mathematics was read only in §1–2 and the parts setting the exponents; it was not reviewed. OpenAI's `comparator`/`landrun` setup is Linux-only and was not run.

## 2. The slot, and why it is 7/8

`SevenEighths.Continuation.nonzero_of_common_signal` concludes L(ρ) ≠ 0 from four inputs. In OpenAI's Lean, 7/8 is hard-coded in all three of the inputs that mention a boundary:

1. a probe J = O(x^{7/8+c+ω});
2. a signal f containing 1/L with J − f = O(x^{β+c−σ});
3. an Euler correction H with ‖H − 1‖ ≤ ½ on Re s > 7/8;
4. the regularized Mellin identity.

`OAI.Bridge.Socket.nonzero_of_common_signal_at` replaces 7/8 by θ. `sSup_le_of_uniform_margin` and `sSup_le_half_of_forall` do the same for the supremum argument; meeting the slot for every θ > ½ is RH. All three print only the standard axioms, and `nonzero_of_common_signal_seven_eighths` derives OpenAI's statement from the general one.

**Where the numbers come from.** The paper's geometry is l_y = l_x + b, ℓ = 1 − 2l_x − b, h = 2 − 3l_x − b. With it, the low estimate (`Parameters.compensated_geometry`, paper eq. 5.10–5.11) gives

  σ₀ = 1 − h/6 + b/12 = 2/3 + l_x/2 + b/4 = 11/12 − ℓ/4.

The high exponent (paper eq. `common-high-exponent`) at d = h, written for general geometry, is

  E = −1 + l_x/2 − b/12 + qℓ + hR + δ(3 − 4l_x − 2b)/2,

with δ = 2a − 1, q = xδ, and R the row exponent of Prop. `detector-counts`. At OpenAI's values this reduces to −(1+3δ)/48 + … , matching the paper. The positivity of −E is their "compensated endpoint certificate", a sum of squares (3+5y){(4vδ − 79)² + 49} + …. Its residual is 49/440640 ≈ 1.1·10⁻⁴, near δ ≈ 0.387 (a ≈ 0.69).

## 3. How far the boundary moves

Script: [`push_boundary.py`](review_checks_2026-10-19/openai_quasi_rh/push_boundary.py), with companions `why_ell.py`, `rowcount_target.py` and `lam0_bind.py`. The scan reproduces OpenAI's point (certificate min > 0 at σ₀ = 7/8) and then varies the geometry.

| Row-count excess R − (1 − δ) | Lowest σ₀ | ℓ |
|---|---|---|
| as proved (×1) | 0.8750 | 0.1667 |
| ×0.75 | 0.8729 | 0.1750 |
| ×0.5 | 0.8708 | 0.1833 |
| ×0 (density-hypothesis strength) | 0.8672 | 0.1979 |

At ×1, ℓ > 1/6 makes the endpoint certificate negative: −0.0011 at ℓ = 0.1677, −0.044 at ℓ = 0.2. The low-side lengths still pass there. At ×0 three constraints fail together near ℓ = 0.205:

- the certificate with R = 1 − δ;
- the central condition h < σ₀ (the `(13/16)+t+2t ≤ 7/8` budget). *Correction (§4k): this is a misreading. In the Lean the 7/8 there is d_max, the top row-norm exponent, which OpenAI set equal to σ₀. The real constraint is prime supply, h ≤ d_max ≤ 37ℓ/7 (`physical_slot_widths`);*
- the Gram length l_y − ℓ − 11b/6 ≥ 0.

**Model limits.**
- D_x, P_x and α = 5/6 are held at the paper's values. P_x and D_x were derived at κ ≈ 3/4; a lower boundary lowers κ, so this should be conservative.
- The floor, principal and geometric budgets are not modelled; only the small-row, central and certificate constraints are.
- The ℓ-only formula for σ₀ is exact given the paper's relations among (l_x, b, ℓ, h).

## 4. Your sequence (cubic → hexagonal → golden → quasicrystal) against their Lean

| Thesis piece | OpenAI's Lean | What it would have to deliver |
|---|---|---|
| cubic | `CubicSieve/` (37k lines), `Cusp/`, `GaussSum/` (23k) | Patterson's cubic theta coefficients (cubic Gauss sums) |
| hexagonal | `Eisenstein/` (53k), `EisensteinTheta`, `UnitSexticWitness` | ℤ[ω] lattice, sextic characters, the slope α = 5/6 |
| involution | `Reflection/`, `Poisson/` | the probe's two exact representations |
| flipping primes | `PrimeRows/` (18k), slots ℓ | longer slots: σ₀ = 11/12 − ℓ/4 |
| perfect squares | endpoint certificate | a larger residual than 49/440640 lets ℓ grow |
| Ward identities | `Moments/` (83k), `Detector/` (42k) | exact moment identities sharpening D_x, P_x, i.e. the row count |
| Krein spaces | `Detector/` | counting zeros off the line as negative squares (Pontryagin index) gives row counts; capped at about 0.867 here (§3) |
| golden / quintic | none | a probe over ℚ(ζ₅) ⊃ ℚ(√5) with a quintic theta |

The last row is the only one that can change the 2/3 floor and the 11/12 first stage, since both come from the cubic theta's exponents. One known obstacle: explicit Fourier coefficients of n-fold theta functions are, as far as I know, available only for n = 2, 3. OpenAI's probe uses the cubic ones, via Dunn–Radziwiłł's cusp expansions. A quintic probe would have to work without them.

## 4a. Degree-n theta: what the exponents become (2026-10-19, later)

**Where the cubic enters.** Every boundary in the paper has the form σ₀ = 1 − h·z₀ + (sieve loss), from C(s) = s − 1 + l_x/2 + h/6 (eq. 5.11).
- z₀ = 1/6 is the principal pole of ζ_F^S(6z) in the scalar Euler factorization (`eq:probe-high`, F = ζ_F(6z)·L(w,χ_u)/L(x,ηχ̄_u)·H). The 6 is the sixth powers in the Poisson frequencies u·a⁶.
- The same 1/6 is the cubic theta's spectral offset: Kubota's theta is the residue at ½ + 1/(2·3) = 2/3, matching the reflection's Γ(s+1/3)Γ(s+2/3) (paper line 2299).
- h is the exponent of the completed theta row: h = ½ in stage I, 13/16 in stage II. The probe's scale relations force h = 2 − 3l_x − b < 2.
- Stage I is the case l_x = h = ½, b = 0, giving 1 − ½·⅙ = 11/12.

**Degree n.** Take a Kubota theta of degree n over a field containing the 2n-th roots of unity, with the same probe. Then z₀ = 1/(2n) (theta at ½ + 1/(2n), frequencies u·a^{2n}), and:

| n | field | z₀ | stage I | stage II (OpenAI geometry) | floor (h < 2) | h needed for ½ |
|---|---|---|---|---|---|---|
| 2 | ℚ (Γ₀(4)) | 1/4 | 7/8 | 155/192 ≈ 0.807 | 1/2 | 2.04 |
| **3** | **ℚ(ζ₃)** | **1/6** | **11/12** | **7/8** | **2/3** | **3.06** |
| 4 | ℚ(i) | 1/8 | 15/16 | 349/384 ≈ 0.909 | 3/4 | 4.08 |
| 5 | ℚ(ζ₅) | 1/10 | 19/20 | 223/240 ≈ 0.929 | 4/5 | 5.10 |
| 6 | ℚ(ζ₃) | 1/12 | 23/24 | 181/192 ≈ 0.943 | 5/6 | 6.13 |

In closed form: stage I is 1 − 1/(4n), the floor is 1 − 1/n, and each unit of row length buys 1/(2n). The n = 3 row reproduces OpenAI's 11/12, 7/8 and 2/3 exactly.

**Reading.**
- **Quintic is worse.** Over ℚ(ζ₅) ⊃ ℚ(√5), each unit of completed-row length buys 1/10 instead of 1/6. On top of the table, it also carries costs the template leaves out:
  - ℚ(ζ₅) has degree 4 with two complex places, so the planar Eisenstein-lattice sieve becomes a 4-dimensional (Huxley-type) number-field sieve, and the reflection has a gamma factor at each complex place;
  - quintic large sieves lose more than Heath-Brown's cubic one, which is already the K + D + (KD)^{2/3} term (paper line 4717);
  - explicit squarefree theta coefficients are, as far as I know, known only for n = 2, 3, and OpenAI's probe uses Patterson's cubic Gauss-sum coefficients (via Dunn–Radziwiłł).

  ℚ(√5) alone contains only ±1, so it supports only n = 2.
- **n = 2 is the "perfect squares" case.** Its floor is exactly ½, but the quadratic theta's coefficients sit on perfect squares. The squarefree part c is forced to 1, there are no Gauss-sum phases, and the probe has nothing to average. So **n = 3 is the smallest degree where this probe exists, and therefore its best case.**
- **What would have to fit, in cubic terms.** Reaching ½ at n = 3 needs h ≈ 49/16 ≈ 3.06, a completed theta row about 3 in log-scale. The probe's scale relations (M + ℓ = 1, h = 1 + ℓ − l_x) cap h below 2. Either a probe with more averaging variables (longer rows) or a degree-2 object with nonvanishing, Gauss-sum-like squarefree coefficients would change the floor. Half-integral weight forms are the obvious degree-2 candidates; whether their coefficients can play this role is open here.

**Scope.** The table assumes a degree-n probe with the same architecture: same scale relations, the same moment and additive sieve exponents, and stage II's b/12 sieve term held fixed. It is a template derived from the paper's formulas, not a construction. The table's quintic numbers are the best case; the costs listed under "Reading" would only make them worse.

## 4b. Cubic, longer theta rows: what the low estimate costs (2026-10-19, later)

**Exact form of the boundary.** The principal residue at w = 1, z = 1/6 of the Mellin weight X^{1/2−z}Z^{x+z−1}Y^{w−1} (paper eq. `probe-poisson-identity`), with the slot normalization P^{1/6}, gives C(s) = s − 5/6 + l_x/3 + ℓ/6. Hence

  σ₀ = 5/6 + (l_x − ℓ)/6 + b/12 (+ moment losses),  h = 1 + ℓ − l_x.

This reproduces 7/8. The gain h/6 counts perfect sixth powers a⁶ in the dual-frequency range Z·P/X. The unmarked theta scale costs (s − 5/6) per unit of length; marked slot primes add P^{1/6} with no s-decay.

**The low side's actual constraints** (paper's own lemmas; M + ℓ = 1 is a choice, not derived):
- *Unmarked row moment* (`lem:unmarked-completed-moment`): Σ|C(Z^N; m)|² ≪ Z^{max(M, 2M−N)}. A longer theta row is free once N ≥ M; rows beyond the theta scale cost (M − N).
- *Marked row moment* (paper 8116, 8306): extra loss (1 + 3ℓ − 2M + d)₊/4, i.e. rows² ≥ Z·P³ to be lossless.
- *Gram/additive sieve* (Prop. `probe-low`): Y′ ≥ P_a^{11/6}, i.e. l_y − d − 11b/6 ≥ 0, cost b/12.
- *Rescaled compensation term* I(X/p, Y/p, Z): X ≥ P.

**Results** (scripts `low_side_lp.py`, `extra_variable_lp.py`, `combined_lp.py`; high side with density-hypothesis row counts R = 1 − δ, the best case):

| Design | low side alone | with high side |
|---|---|---|
| current (marked loss 3ℓ) | 31/36 ≈ 0.861, h ≈ 0.90 | 0.861, h ≈ 0.85 |
| slot primes averaged into the marked moment (loss ℓ), rescaled term kept | 5/6, h = 1 | 0.858, h ≈ 0.85 |
| primes averaged, compensation without the rescaled term | below 0.71 and still falling at the grid edge (ℓ = 2, h ≈ 2.7) | 0.858, h ≈ 0.85 |

1. In the current design the two row moments together cap P ≤ Z^{1/3}, so h < 1 and σ₀ ≥ 31/36. The "h < 2, floor 2/3" in §4a was too generous for this design.
2. The extra averaging variable that helps the low side is averaging the marked moment over the slot primes, so the large-sieve family is rows × prime tuples: rows² ≥ Z·P instead of Z·P³. This is a hypothesis; it would need a new marked-moment lemma. With the compensation also redesigned so X is never rescaled by p, the low estimate no longer limits h. Each unit of slot length costs ℓ/8 and gains ℓ/6.
3. **The wall then moves to the high side.** With R = 1 − δ, the high exponent at δ → 0 requires
   σ₀ > (1 − l_y − ℓ)/2 + 5h/6,
   which rises by ℓ/3 per unit of slot length. These are Poisson rows u up to Z^h whose Hecke L-functions have zeros just right of ½ (a ≈ 0.51, the detector floor). Even at density-hypothesis counts there are ≈ U of them, so every design stops near **0.858** with h ≈ 0.85. *Correction (§4k): the 0.858 came from the misread h < σ₀. With the true supply constraint the walls are 31/36, then 5/6, then lower; see §4k.* At OpenAI's point this bound is 0.854, just under 7/8: not yet binding for them, binding as soon as h grows.
4. So longer rows need **better-than-density-hypothesis zero counts near the critical line** for the sextic Hecke family. That is the same kind of statement as the goal, which makes this route circular as it stands.

**Scope.** The high-side model holds D_x, P_x, α and the floor/principal/geometric budgets at the paper's forms and uses the general-geometry form of `eq:common-high-exponent`. The averaged marked moment and the rescale-free compensation are hypotheses, not lemmas.

## 4c. The Brandt/Eichler–Selberg family as a probe (2026-10-20)

**Question.** RHClose's `GlobalTraceMomentObstruction` records that the level-aspect trace average collapses onto perfect squares. OpenAI's principal row collapses onto perfect sixth powers. Counting squares would raise the gain per unit length from 1/6 to 1/2. Can a twist of the Brandt family put 1/L(s, η) at s while keeping the square-only main term?

**Algebra.** Under the natural average, E[a(n)] → 1 if n is a square and 0 otherwise, for weight 2 with a(n) unnormalized. So for any twist b, Σ b(n)·E[a(n)] keeps only b on squares.
- Putting 1/L(s, η) at s is easy: choose b(m²) = μ(m)η(m)m^{−s}. But the main term is then exactly the Möbius sum Σ μ(m)η(m)m^{−s}, the input of `MoebiusDoor`, and the family adds only noise.
- The Hecke–Möbius average gives E[1/L(s, f⊗η)] → L(2s, η²)/L(4s, η⁴), which puts the 1/L at 4s.
- For the family to do work, squarefree non-squares c would have to survive with Möbius-like values, E[a(c)] ∝ μ(c). In OpenAI's probe that survival comes from the cubic theta's Gauss-sum coefficients (γ₂³ = μα) averaged against the sextic character family.

**Numerics** ([`brandt_square_collapse.sage`](review_checks_2026-10-19/openai_quasi_rh/brandt_square_collapse.sage); S₂(Γ₀(p)), the cusp part of the Brandt module, n ≤ 60, η = (−4/·)):

| p | dim | rms E[a(c)], c squarefree | mean E[a(c)]·μ(c) | Hecke–Möbius deviation | Möbius-on-squares probe vs plain sum (s = 0.8) |
|---|---|---|---|---|---|
| 167 | 14 | 1.19 | −0.06 | 0.57 | 1.28 vs 1.35 |
| 503 | 42 | 0.36 | −0.03 | 0.14 | 1.22 vs 1.35 |
| 1009 | 83 | 0.20 | −0.02 | 0.07 | 1.29 vs 1.35 |

Squarefree averages go to 0 with no μ(c) correlation (Möbius survival would give about +1). The 4s placement is confirmed. The Möbius-on-squares probe reproduces the plain Möbius sum up to finite-level noise.

**What a probe built on it gives: nothing beyond `MoebiusDoor`.** The squares supply the counting gain (ζ(2z), pole at ½), but no 1/L(x, η) comes with it. Forcing one through the weights turns the signal into the Möbius sum itself. The probe's direct bound would then have to bound that sum independently. The family offers no cancellation for it: Deligne's bound is trivial, and the spectral large sieve gives only the Cauchy–Schwarz size. So it reduces to `MertensSqrt`-type input, which is circular. The standard alternative weightings behave the same way: harmonic (Petersson) weights give δ at c = 1, and L-value weights give a character χ(c)c^{−1/2} rather than μ(c). The square-only law is exactly what blocks Möbius survival. OpenAI's character family avoids it because the squarefree part of their probe carries Gauss sums whose cube is μ times a character.

## 4d. ℤ[ω] families from the Brandt/A₂ material, and the Krein reading of μ (2026-10-20)

**Where OpenAI's Möbius actually comes from.** Numerically ([`zomega_families.sage`](review_checks_2026-10-19/openai_quasi_rh/zomega_families.sage)), with primary π ≡ 2 mod 3 and ψ(x) = e(Tr(x/(π√−3))), the normalized cubic Gauss sum satisfies γ(π)³ = +π/|π|. This holds exactly at the ten split primes 7–79, and at four products of two primes. So the sign in OpenAI's γ₂³ = μα is a convention (π versus −π changes α by −1 per prime). The intrinsic μ arises in the principal (sixth-power) row. There the twisted character becomes principal and its Gauss sum is a Ramanujan sum: c_p(1) = Σ_{x≠0} e(x/p) = −1, so c_c(1) = μ(c). This matches the paper's local evaluation, g_{χ^r}(p^t, ·) = Q^t·1 − Q^{t−1}·1 when 6 | r.

**Krein reading.** For squarefree c, μ(c) = (−1)^{ω(c)} is the parity of one removed constant mode per prime: all p-th roots of unity sum to 0, and dropping the constant leaves −1. That is a Krein-type index whose negative direction at each prime is the constant mode. In the thesis framework this is the Ward/photon line (Brandt row sums σ₁). The probe, however, needs this sign paired with a random-phase partner whose cube gives it: γ(c)³ = (sign)·(angle), with γ spread around the circle. In operator terms, that means a Γ whose cube is the Krein involution (times a character), with spread eigenphases.

**Families tested** (sextic twists D: 60 primary split primes of norm < 400):

| Family (thesis source) | Squarefree coefficient | Family average | Möbius survival |
|---|---|---|---|
| A₂ lattice theta (hexagonal; Epstein zeta = ζ·L(χ₋₃)) | r_{A₂}(p)/6 = 2 > 0 | positive | no (no sign) |
| j = 0 CM curves y² = x³ + D (the hexagonal supersingular vertex, e.g. at p = 167) | Jacobi sum = Hecke character × sextic symbol | 0.14, 0.19, −0.01, −0.03 → 0 | no (character family) |
| Bare cubic Gauss sums g(χ_c) (Patterson; OpenAI) | unit modulus, cube = angle, twisted multiplicative | biased (Heath-Brown–Patterson pole at 5/6) | yes |

The Brandt and quaternion objects are GL(2)-type: Jacquet–Langlands keeps their coefficients Hecke-multiplicative, and their Jacobi sums are ratios of Gauss sums in which the random phase cancels. Bare Gauss sums with twisted multiplicativity come only from metaplectic (theta) objects. So within the Brandt/A₂ material no family keeps its squarefree part with Möbius-like values; the one that does is OpenAI's own.

**Lead (literature, not checked here).** The natural ℤ[ω] setting that combines the hexagonal symmetry, involutions and cubic Gauss sums is the A₂ Weyl group multiple Dirichlet series, Σ_c g̃(c)·L(s, χ_c)·N(c)^{−w}. As I recall, Brubaker–Bump–Friedberg and Friedberg–Hoffstein show its functional equations generate the A₂ Weyl group, of order 6. OpenAI's two representations (reflection and Poisson) are two involutions of this kind. As I recall, that theory's known outputs are mean values and nonvanishing results, not zero-free regions.

## 4e. The 6π cover and the complex-time construction (2026-10-20)

**The target.** The normalized cubic Gauss sum is a cube root of the prime's angle: γ(π)³ = π/|π|. This holds to 10⁻¹³ at all 115 split primes below 1,500. Its phase is therefore defined on a three-sheeted (6π) cover: arg γ = arg(angle)/3 + 2πk/3. The sheet k ∈ {0, 1, 2} is the random-looking content the probe needs. The counts are 49/31/35, consistent with uniform (p ≈ 0.10); Heath-Brown–Patterson proved equidistribution. The sequence is saved in [`cubic_gauss_sheets.csv`](review_checks_2026-10-19/openai_quasi_rh/cubic_gauss_sheets.csv) (`sheets.sage`).

**The construction tested.** `KISSING_COMPLEX_TIME_INVOLUTION_SWING_2026-09-12.md` builds the phase-dependent involution F(z) = I − P + cos z·X + sin z·Y on the twelve contacts. Two flips give exp(−i(z₂−z₁)Z), and the proposed prime step is δ_q = −i(ρ−½)log q. It states that the geometry has not yet supplied "a 6-pi rather than 2-pi winding prescription" or the branch selection. `SIGNED-COMPLEX-WAVE-2026-09-24.md` gives the clock C_P(z) = exp(z·T_P) and the phases cos(2γ log n). `FrobeniusTrace` gives e^{−iBt} and the Frobenius angles. Both natural per-prime phases were wound on 6π, and the sheet was read as the 2π turn:

| Model | sheet match | shuffled null | p | phase correlation | p |
|---|---|---|---|---|---|
| time phase t·log p, best t ∈ (0, 300] | 0.522 | 0.513 | 0.39 | +0.18 (null +0.21) | 0.90 |
| Frobenius angle 3θ_p, best of 14 level-167 eigenforms | 0.504 | 0.452 | 0.01 | +0.08 (null +0.11) | 0.80 |
| golden doublet only | 0.409 | 0.413 | 0.61 | +0.03 | 0.53 |

The only nominal hit (p = 0.01, one of six tests) was checked out of sample. The rule chosen on p < 1,500 (form #9 in the degree-12 orbit, fixed relabeling) matches 0.327 on 156 new primes 1,500 < p < 4,000. Chance is 0.333 ± 0.038 (z = −0.17), so it was selection luck. Scripts and data: `ct_data.sage`, `ct_data_oos.sage`, `ct_analysis.py`, `ct_oos.py`, `ct_data*.json`.

**Reading.** Neither the time phases nor the Frobenius phases, golden doublet included, predict the Gauss-sum sheets. This is expected: the sheet is a cubic-reciprocity invariant over ℤ[ω], and level-167 Hecke data and log-p phases carry no cubic-residue information. A construction that reproduced the sheets would have to take the cubic residue symbol as input, as the Gauss sum itself does. The open "6π winding prescription" in the kissing note is exactly that missing input.

**S6 eversion and spectral triple** (`S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md`, `SPECTRAL_TRIPLE_REENTRY_2026-09-12.md`, read 2026-10-20).

The S⁶ rotation cos(πt)I + sin(πt)J_x is a half turn to the antipode. Its complex-time fiber ρ(z) = e^z has Lean-proved 2πi periodicity. Because J_x is a complex structure, e^{(π/3)(2k+1)J_x} for k = 0, 1, 2 are the three cube roots of −1. So the geometry hosts the three sheets (an operator whose cube is the involution), and lifting the fiber to e^{z/3} gives the 6πi period. It contains no prime and cannot select k per prime.

The spectral triple gives W(Φf) = D_Φ(f) − Var_ν(f)/8 and RH ⟺ D_Φ ≥ Var/8: the positivity route, with no phases or characters. A zero-free strip does not give a uniform Poincaré constant.

Neither document makes a per-prime prediction to test. The missing input remains the cubic residue symbol (cubic reciprocity), which selects the sheet.

**Chirality** (`chiral_sheets.sage`; Lean `OAI/Bridge/Chirality.lean` on the fork, commit `22ce41883`). The mirror rule k(π̄) = −k(π) holds at all 115 primes, and Lean proves the chiral image of OpenAI's `breveGamma2` is a cube root of the mirrored angle (standard axioms only). Choosing the right-handed prime at every p gives sheet counts 49/33/33 (χ² = 4.45, not significant). Chirality pairs sheets 1 ↔ 2 exactly and leaves sheet 0 alone: it fixes the orientation of the 6π winding but selects nothing. The gamma reflection's chiral facts are already OpenAI's: `gammaMultiplier_neg` (R(−s) = R(s)⁻¹) and `gammaMultiplier_norm_imaginary` (|R(iu)| = 1).

## 4f. The signed Kohnen packet (`L_AUTOMORPHIC_BRIDGE_2026-09-20.md`, read 2026-10-20)

The bridge note ties the signed weight-3/2 Kohnen packet in S⁺_{3/2}(668) to the golden Brandt packet at 167. The Hecke intertwiners are exact (T(q²) ↔ T_q at 11 golden levels), and the bridge then runs through Gross–Kohnen–Zagier, Bruinier–Ono, Du and Zhu to heights and L-values. Its target, transfer (5), is window-side positivity.

Against OpenAI's slot, the signed coefficients are the degree-2 analogue of the Gauss-sum sheet. Waldspurger fixes c_f(D)² ∝ L(½, f⊗χ_D), so the sign is a branch on a two-sheeted cover. On receipt 110's data ([`kohnen_signs.py`](review_checks_2026-10-19/openai_quasi_rh/kohnen_signs.py); 51 fundamental D with |D| ≤ 400) the signs split 27/24 at both embeddings. Their agreement with (D/p), for p = 2 to 13, is 0.42–0.57, with no relation, and the two embeddings agree 27/51 of the time. So the signs are random-looking and follow no character.

What separates them from the probe's coefficients is reciprocity. Cubic Gauss sums satisfy g(c₁c₂) = g(c₁)g(c₂)·(cubic symbol); that is what lets OpenAI's high series factor into an Euler product carrying 1/L. Weight-3/2 coefficients have multiplicative structure only along squares (the Shimura relation c(|D|m²) ↔ c(|D|)). The negative-discriminant index set is not closed under products, and nothing relates c(D₁) and c(D₂) beyond |c(D)|². The bridge supplies random signs tied to the golden packet; a law for combining them across D is what would be needed, and none is known.

## 4g. Lowering the boundary to 0.874 in OpenAI's Lean (2026-10-20)

**Literal swap.** On a temporary branch of the fork, every literal 7/8 (483 occurrences in 84 files under `OAI/NumberTheory/DirichletL`) was replaced by 437/500. Each file was then compiled against the original build ([`boundary_0874_perfile.txt`](review_checks_2026-10-19/openai_quasi_rh/boundary_0874_perfile.txt)). Twelve files still compile, including `ParametersCentralBudget` and `ParametersHighData`, whose budgets keep their slack. 72 fail, with 158 interface mismatches against the old dependencies and 19 genuine arithmetic breaks in 13 files. Every arithmetic break is a constant tuned to 7/8, not a failure of the method:
- normalization 7/8 − 11/16 = 3/16 (`Supremum:42`, `NonfloorTransport:133`, `NormalizedTransportSaving:87`);
- κ = 3/4 + 2(β − 7/8) (`Energy/ReferenceDeletionCapacity:78`);
- the range β − 7/8 ≤ 1/8 (`FinalAssemblyHigh:115`, `HighFromMoments:114`);
- Euler-region decay exponents (`EulerRegion:32`, `GlobalRegion:23`, `PrincipalSignalComparison:82`);
- small-row and transport side conditions (`SmallDyad`, `SmallTail`, `PhysicalSmallTail`, `NormalizedTransport`).

All of these could be re-derived from the boundary. The swap was then reverted.

**Substantive test.** The binding inequality is the endpoint certificate, `Endpoint.balanced_endpoint_margin` (49/440640 ≤ −E). Its geometry enters through four constants: C₀ = −1 + l_x/2 − b/12 + h, the δ-coefficient (3 − 4l_x − 2b)/2, ℓ, and h. Boundary 437/500 with OpenAI's b = 1/8 requires ℓ = 64/375, l_x = 2113/6000 and h = 1637/2000, so C₀ = −19/1200 and the δ-coefficient is 503/750. `OAI/Bridge/Boundary0874.lean` (on `thesis-bridge`; copy in review_checks) proves, with only the standard three axioms:
- `exponentAt_openai`: at OpenAI's constants the general exponent is exactly their `balancedExponent`;
- `certificate_fails_at_0874`: at the 0.874 geometry the exponent is positive at δ = 97/250, y = 0 (E ≈ +0.0051), so the certificate fails.

The §3 scan finds no other b that rescues 0.874 (best minimum −E ≈ −0.004 at ℓ = 0.17). Moving below 7/8 therefore needs a stronger row count, not re-tuned constants.

## 4h. Which row-count input must improve for 0.874 (2026-10-20)

**The row count, rebuilt** ([`rowcount_levers.py`](review_checks_2026-10-19/openai_quasi_rh/rowcount_levers.py); it matches `Endpoint.balancedRowCount` to 2·10⁻⁴). For a bin with δ = 2a − 1 and amplitude ratio x:
- inverse count A_I(r) = 1 − δ[r + 2c_M x(1 − r)];
- plain count S_t(r) = 1 − δ[2m + 2c x(1 − 2m)], with m = t − r;
- long count L(t) = 1 − δ + (α − δ)(t − 1).

R is the minimum over t of the larger of the A_I/S_t crossing value and L(t). The baselines are α = 5/6 (sixth-power amplification), c_M = ½ (Lemma `marked`: z_M = (1 − r)/2) and c = 1/(6κ) = 2/9 (Lemma `plain`), so that D_x = 3 − x − 4cx and P_x = (2 − 4cx)(1 − x).

**Two fronts at boundary 0.874** (OpenAI's b = 1/8; worst E = +0.0052). Script: [`rowcount_joint.py`](review_checks_2026-10-19/openai_quasi_rh/rowcount_joint.py).
- x = 0, a ≈ 0.62. Capacities cannot help (they multiply x); α must fall from 5/6 to **0.808**.
- x = ½, a ≈ 0.69. OpenAI's R = 0.661, while 0.654 is needed (about 11% of their excess over the density hypothesis). With α = 0.808, the inverse capacity c_M must rise from ½ to **0.634 (×1.27)**, or the plain capacity c by ×2.39.
- α alone would need 0.625. The free gain from κ = 2σ₀ − 1 is negligible.

**Lean anchors.**
- α: `Moments/AmplificationGlobal.lean`, through `full_column_unchanged` and `gauss_sixth_frequency` (the sextic Gauss row is unchanged at p⁶·h) and `polynomial_amplification`. `Moments/AmplificationEnergy.outputRow` (u ↦ a⁶u) is the lift.
- c_M: the width conditions r + 2z < 1 and 2r + 8z < 3 in `Descent/Basic.lean:11–24`, `Dictionary/InverseMarkedPadding.lean:163` and `Inversion/InitialCanonicalState.lean:64`. ×1.27 means the descent must hold with roughly r + 1.58z < 1, a stronger moment estimate.

**Why α = 5/6, in Tom's terms.** Amplification lifts each row u to the rows u·a⁶ (P = (H/U)^{1/6} of them), and it works because sextic characters cannot see sixth powers. So α = 1 − 1/6 is forced by the hexagonal (sextic) structure. A pentagonal (fifth-power) amplification would give α = 4/5 = 0.800, past the 0.808 needed. It would require characters that cannot see fifth powers, that is, order-5 (ℚ(ζ₅)) characters. No family is blind to both, since gcd(5, 6) = 1: the 5-fold and 6-fold structures are frustrated. Switching wholesale to ℚ(ζ₅) loses the theta gain (1/10 against 1/6; §4a). The ingredient this points to is a mixed construction, keeping the hexagonal cubic theta for the signal while drawing the amplification from a 5-fold structure. No such construction exists in OpenAI's proof or, as far as I know, in the literature. The Ricci-flow photon shedding (`RicciClip`; I − P_photon) is the constant-mode removal behind μ (§4d), not the amplification.

**The fifth-power step in Lean** (`OAI/Bridge/FifthFrequency.lean` on `thesis-bridge`, uncommitted; copy in review_checks). OpenAI's `gauss_sixth_frequency` is two rewrites: `sexticGauss_unit_scale` (g_a(b·h) = χ_a(b)⁻¹·g_a(h)), then `supported_sixth_value` (χ_a(v⁶) = 1). The fifth-power target g_a(p⁵h) = g_a(h) stops after the first rewrite with the unsolved goal χ_a(p⁵)⁻¹·g_a(h) = g_a(h): it needs the sextic character to be blind to fifth powers. Proved instead, with only the standard three axioms:
- `gauss_fifth_frequency`: χ_a(p)⁻¹·g_a(p⁵h) = g_a(h). The fifth-power shift leaves the residual sextic phase χ_a(p).
- `gauss_fifth_frequency_ne`: whenever χ_a(p) ≠ 1 and g_a(h) ≠ 0, the shift is not an invariance.

A 5-fold amplification on this family therefore lifts each row with an a-dependent sixth root of unity attached. Those phases are exactly what the coherent sum over lifts u·a⁵ cannot absorb.

**Elser–Sloane / E₈ Coxeter as the source of the phases** (read 2026-10-20: v1 manuscript §4–5, ch13 §13.1.10, `04_substrate/sage/15_elser_sloane_rotation_brandt_spectrum.sage`). E₈ is both an Eisenstein (rank-4 ℤ[ω]) lattice and the icosian ring (a rank-4 ℤ[φ]-module), so it holds the 6-fold and 5-fold structures together. Its Coxeter element has order h = 30 = lcm(5, 6), with exponents parallel {1, 11, 19, 29} and perpendicular {7, 13, 17, 23}; the √5 Galois swap (the thesis's Wick rotation) exchanges the two sets. The sixth roots of unity, and so the residual phase χ_a(p), lie inside these 30th roots. E₈ is therefore the right container.

The values are another matter. The canonical 30-fold phase of a prime is its Frobenius in ℚ(ζ₃₀), i.e. p mod 30. Test ([`coxeter_sheets.py`](review_checks_2026-10-19/openai_quasi_rh/coxeter_sheets.py); 271 split primes below 4,000):
- sheet against p mod 30: χ² = 5.79 on 6 df;
- sheet against the parallel/perpendicular side: χ² = 5.39 on 2 df. That is driven by sheets 1 against 2, which depend on the chirality convention (which prime above p is π).

The convention-free test, sheet 0 against not-0, gives 39% (parallel) against 46% (perpendicular), z = −1.15. Neither the E₈ Coxeter phase nor the Elser–Sloane side predicts the sheet. Fixing it per pair of primes requires the sextic residue symbol (p/a)₆ as input.

**Brandt "row counts".** The thesis counts are the number of Brandt rows `ssH(q)` ≈ q/12 (`SupersingularTowerInput`), the row sums σ₁(m) (Ward), the hom-shell entry certificates, Kesten–McKay eigenvalue distributions and Jensen zero counts for a single entire function (`HadamardGeneral`). OpenAI's row count (`Detector/FinalAssemblySourceCount.balanced_source_count_from_raw_moments`) bounds how many sixth-power-free rows u ∈ ℤ[ω] with q_u ≍ Z^d carry a zero of L(s, η·χ_u) in a bin at real part a. Only Kesten–McKay is a growing-family count, and it counts Hecke eigenvalues of weight-2 Brandt forms, not zeros of the sextic Hecke family.

## 4i. The Wick rotation against the slot (2026-10-20)

**Read in full:**
- Lean: `RHClose/CanonicalWickTrace.lean`, `RHClose/WickCovariance.lean`, `ClassicalRH/WickMagicGap.lean`, `ClassicalRH/WickFunctionalEquation.lean`, `Confluence/GoldenSpiralQuarterTurn.lean`, `YMClay/WickRotation.lean`.
- Chapter text: ch04 §4.5.2c (golden fold as Wick rotation), the Wick-versus-magic-angle passage, and items (x)–(xi) (the two corners; the two Wick faces); `proof.md` scaffold B.
- Sage: `04_wick_rotation`, `121_wick_nonvanishing`, `245b_wick_resonances`, `61_golden_spiral_wick_euler`, `105_wick_euler_phi`, `118_wick_weyl_fibonacci`, `12_wick_atkin_lehner`.
- `verification/September13WickCurvature.md`.

**The Wick rotation in the thesis has three faces.**
1. *Complex time.* Z(z) = Σ wᵢ e^{z fᵢ}. On the imaginary axis the phases have unit modulus, and Z(0)Z''(0) − Z'(0)² = ½ Σᵢⱼ wᵢwⱼ(fᵢ − fⱼ)². The involution-even version is flat at z = 0 with no centering assumption (a free Ward identity), and its curvature is the covariance. Lean, standard axioms only.
2. *The involution J.* This is the golden Galois swap √5 → −√5. The thesis identifies it with Fricke/Atkin–Lehner, the S-map τ ↦ −1/τ and the functional equation (Ihara palindrome u ↦ 1/(qu)). Poisson summation is its additive face.
3. *The time corner.* η ↦ iη on ℤ[i] (j = 1728) sits beside the space corner ℤ[ω] (j = 0). The Ricci flow sheds both.

**Each face is already in OpenAI's proof.**
- Face 1 is their centering. The plain fourth moment subtracts a comparison product so that the main terms cancel. The continuation multiplier exp((s − 5/6)²) is an even Gaussian, flat at its centre 5/6, which is the cubic-theta pole.
- Face 2 is their Poisson step. The rows u·a⁶ are the Poisson-dual frequencies, and the reflection is their Prop. `completed-reflection`. The marked-moment recursion behind c_M applies two Poisson transforms per step, i.e. a half-turn.
- Face 3 is the n = 2 template (§4a, §4f). It has quartic characters and α = 3/4, but it needs a theta with squarefree support, and none is known.

**One new exact identity** ([`wick_zeta5.sage`](review_checks_2026-10-19/openai_quasi_rh/wick_zeta5.sage)):
- The orbit-a pair {1/φ, −φ} of B₂(167) (factor T² + T − 1 of its charpoly) consists of the ζ₅ periods ζ + ζ⁻¹ and ζ² + ζ⁻².
- σ₂ : ζ₅ ↦ ζ₅² is Frobenius at 2, the isogeny degree q. It has order 4, σ₂² is complex conjugation, and on ℚ(√5) it is √5 → −√5, swapping the pair.

So the thesis's Wick is a true quarter-turn on ℚ(ζ₅) whose square is CPT; this is the Galois form of G = φ·i. It is the order-5 structure that the α lever needs (§4h) and that ℤ[ω] cannot carry. It does not give a theta function over ℚ(ζ₅).

**The c_M lever and the Wick covariance.** c_M = ½ is the cost 2z of generic prime marks in Lemma `marked`, the sextic form of Heath-Brown's (AB)^{2/3} term in the cubic large sieve.
- Dunn–Radziwiłł (arXiv 2109.07463, Thm 1.4) prove under GRH that this term is sharp. The obstruction is the theta main term, with β_b = g̃(b) as the example.
- Their Props 9.1–9.2 subtract that main term, which is the WickCovariance shape (second moment minus the coherent mean). The corrected sum beats (AB)^{2/3} by ρ(ε) < 10⁻⁴.
- This needs sequences in C_η(B, w) with 0 < η ≤ ¼, i.e. cancellation to B^{1/2+η} against every Hecke character. OpenAI's region gives only η = 3/8 (θ = 7/8).
- A bootstrap therefore needs Re s > 3/4 first. Even then the saving is about 10⁻⁴, against the ×1.27 needed.

**Verdict.** The Wick rotation is the engine of OpenAI's row count (Poisson rows, reflection, centering), not a missing part. What is missing is two quantitative estimates, α ≤ 0.808 and c_M ≥ 0.634, and none of the thesis's Wick identities moves either number.

**The doubling is a double copy (Tom, 2026-10-20).** In Lemma `reflected-energy` the dual length is T_d = 2H + 2A₀ + 2z_a − N_* − N₀ − 3B₀. The residual row and the active marks enter through the squared reflection modulus M_ref². This is the cubic-theta Voronoi step, with dual length B²/A rather than the A/B of an ordinary Poisson step. A Gauss sum is the amplitude (|g|² = N, the Born rule), and the theta reflection squares its conductor. That is where c_M = ½ comes from, and Dunn–Radziwiłł show it is sharp for generic coefficients.

What a single copy would buy ([`single_copy.py`](review_checks_2026-10-19/openai_quasi_rh/single_copy.py), the §4h row-count model, OpenAI's b = 1/8):

| inputs | boundary |
|---|---|
| OpenAI (double copy) | 0.8750 |
| single copy, c_M = 1 | 0.8741 |
| single copy with α = 4/5 or α = 3/4 | 0.8740 / 0.8738 |
| golden copy c_M = 1/φ; α = φ/2; both | 0.8741; 0.8749; 0.8740 |

**Tom's reason, taken as given** (`proof.md`, "the gluing is the double copy", scripts 55–59, 63; `RHClose/KreinCharacterCancellation`, `KreinColorHalves`, the octant chain). Two copies glued by the Wick J = sgn(S) give |S| = S·J ⪰ 0, so the double copy is reflection positivity. In OpenAI's row count the 2 occurs on both sides:
- *Gain:* detection is |amplitude|². ‖∏ marks‖² ≥ U^{2qz}, and the plain count uses "two copies of S_m" (their words, Prop. `detector-counts`).
- *Cost:* the squared reflection modulus, z ≤ (1 − r)/2.

In A_I the two cancel exactly, since 2·c_M = 1 gives A_I = 1 − δ[r + x(1 − r)]. So a golden copy applied to both sides (gain φqz, cost z ≤ (1 − r)/φ) changes nothing. It helps only asymmetrically, with the glued double copy kept for positivity and detection and the conductor charged once or φ times. That is the case tabulated above.

The wall behind it is m ≤ ½, from the pointwise bound U^{δ·min(m, 1−m)} (Prop. `detector-witness`). That bound is the functional equation of the plain polynomial, whose fixed axis is the thesis's W₁₆₇ reflection line. It caps t = r + m at 3/2 and is untouched by any copy factor.

Even a perfect single copy moves the boundary by only 0.001.

**Exact version over ℚ(√5)** ([`golden_interior_exact.sage`](review_checks_2026-10-19/openai_quasi_rh/golden_interior_exact.sage), [`golden_fronts_exact.sage`](review_checks_2026-10-19/openai_quasi_rh/golden_fronts_exact.sage), [`golden_maxcheck.sage`](review_checks_2026-10-19/openai_quasi_rh/golden_maxcheck.sage)). Method:
- The row count is in closed form: R = 1 − δ + (α − δ)δP/(2J), with J = (α − δ)D + δP, D = a₁ + s₁, P = a₁s₁, a₁ = 1 − 2c_M x, s₁ = 2 − 4cx.
- E is written with φ as an element of ℚ(√5), so φ² = φ + 1 is applied throughout.
- δ and x are eliminated by resultants from {E = 0, ∂_δE = 0, ∂_xE = 0}. The roots are matched against a numerical global maximum, with margin 0 rather than OpenAI's −49/440640.

Results:
- **OpenAI:** σ₀* = 0.874957200615, the root of s² − (46809/25840)s + 15245321/18604800. It binds on the edge x = ½, δ = 0.3867. With their margin the root is 0.874978, so 7/8 holds with room.
- **Golden (α = φ/2, c_M = 1/φ):** σ₀* = 0.873993452207. It binds at an interior point, δ = 0.2685, x = 0.1563.
  - σ₀* is a root of an irreducible quartic over ℚ(√5), degree 8 over ℚ, with very large coefficients.
  - The φ identities do not cancel it to an expression in φ, because the other inputs (11/12, b = 1/8, c = 2/9, the 3/2 cap) are OpenAI's rationals.
  - One clean critical value does appear, σ₀ = 1009/1152 − √5/384 = 0.870045, but it is 0.004 below the true maximum and does not bind. The next wall is the x = 0 front at δ ≈ 0.25, set by the long-count range t ≤ 3/2 and the geometry (h, ℓ), not by the marks. The φ values sit at the §4h thresholds (φ/2 = 0.809 against 0.808), but they are hypothetical inputs, not derived.

## 4j. The golden certificate in Lean (2026-10-20)

`OAI/Bridge/GoldenEndpoint.lean` on `thesis-bridge` (uncommitted; copy in review_checks, with its certificate generator [`golden_cert.sage`](review_checks_2026-10-19/openai_quasi_rh/golden_cert.sage)). It compiles cleanly against OpenAI's tree, and every printed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

| theorem | content |
|---|---|
| `rowCount_openai` | the row count with (α, c_M, c) as parameters equals OpenAI's `balancedRowCount` at (5/6, ½, 2/9) |
| `rowCount_mono_al`, `rowCount_mono_cM` | the count improves as α falls or c_M rises |
| `golden_al_eq_cos` | α = φ/2 = cos(π/5) (Mathlib `cos_pi_div_five`) |
| `golden_cM_eq` | c_M = φ⁻¹ = φ − 1 (`inv_goldenRatio` with φ + ψ = 1) |
| `golden_al_le`, `golden_cM_ge` | φ/2 ≤ 40451/50000 and 309/500 ≤ φ⁻¹, from 2.236 ≤ √5 ≤ 2.23608 |
| `cert_square`, `cD_pos` | 4A·P = (2Aδ + B)² + Δ, with Δ > 0 on [0, ½] |
| **`golden_certificate`** | with α = φ/2 and c_M = φ⁻¹, the endpoint exponent is < −1/10000 on all of 0 ≤ δ ≤ 5/6, 0 ≤ y ≤ ½, at boundary **8741/10000 < 7/8** |
| `openai_fails_at_8741` | at the same boundary OpenAI's inputs give a positive exponent at (97/250, 0) |

The golden inputs enter as the parameters of the row count. Lean proves what they would buy, not that they hold: proving them means proving Lemma `marked` with the marks charged φ times rather than twice, and an amplification step with slope cos(π/5). The rest of OpenAI's chain at 8741/10000 (the parameter files of §4g) is not redone here.

## 4k. The ceiling, wall by wall, in Lean (2026-10-20)

**What binds.** These are the paper's two exponents, with the structural constants as free parameters ([`ceiling_constants.py`](review_checks_2026-10-19/openai_quasi_rh/ceiling_constants.py), [`ceiling_lp.sage`](review_checks_2026-10-19/openai_quasi_rh/ceiling_lp.sage)):
- z₀, the theta gain per unit row length;
- κ, the cross-row cost: a bin of U^R rows costs U^{κR}. It is 1 in `lem:high-bin`, where rows are bounded one by one;
- z_c, the small-row z-contour. It is 17/50, from `D₁`: Re z ≥ 17/50 makes p^{1−w−6z} converge down to Re w = −1/100.

Fixed in the model:
- the low side C(s) = s − (1 − z₀) + (½ − z₀)l_x + z₀ℓ, with the M − 1 penalty;
- the Gram length l_y ≥ 11b/6;
- prime supply ℓ ≥ 7h/37.

On the high side, rows whose zeros sit at a → ½ exist for every row (under RH they are on the line), so R = 1 there. That gives the floor (1 − l_y − ℓ)/2 + h(κ − z₀) ≤ σ₀, which is necessary for any detector floor (`floor_le_bin`). The marked and rescaled losses are dropped, so each wall below binds OpenAI's design a fortiori.

| what is assumed | wall | binding constraint | Lean |
|---|---|---|---|
| OpenAI's current low side (marked loss 3ℓ) | 31/36 ≈ 0.861 | marked moment | (scan) |
| rows bounded one by one (κ = 1) | **5/6** | high floor + low side, h = 1 | `ceiling_rowwise` |
| cancellation down to the Gauss-sum bias (κ = 5/6) | 373/496 ≈ 0.752 at z_c = 17/50; **3/4** for any z_c | high floor | `ceiling_bias`, `ceiling_bias_any_contour` |
| any cancellation (κ arbitrary) | **583/832 ≈ 0.701** at z_c = 17/50 | small rows + Gram + low side; high side unused | `ceiling_any_cancellation` |
| small-row contour at z_c = 1/4, κ = 0 | none left in the model | (other lemmas) | — |
| reaching ½ | needs z₀h ≥ ½, i.e. **h ≥ 3** at z₀ = 1/6 | low side | `half_needs_three` |

Each wall is attained: the exact LP optima are in Lean as `*_attained`. All theorems print only the standard axioms. File: `OAI/Bridge/Ceiling.lean` on `thesis-bridge`, uncommitted; copy in review_checks.

**The thesis candidates against the walls.**
- *Krein/Ward cancellation across rows* (κ < 1): `KreinCharacterCancellation`, the Ward/Eisenstein bias, the potential split "forward + backward cancel, the Eisenstein bias survives" (m24_k3 §6).
  - Read on OpenAI's rows, it says: the cusp-like rows cancel and the theta/Eisenstein bias survives. That is κ = 5/6, because the bias of cubic Gauss sums is X^{5/6} (Patterson; Dunn–Radziwiłł under GRH).
  - It would move the wall from 5/6 to **3/4**.
  - It needs a signed sum over Poisson rows with that much cancellation, a dispersion-type estimate. DR have one only under GRH. [I for κ = 5/6 as the bias exponent of the row sum; T in Lean for what it buys.]
- *Finite Krein swaps* give exact halvings (1/2, 1/4, 1/8). These are constant factors, so they do not change κ.
- *Below 0.70*: `ceiling_any_cancellation` does not use the high side, so no cancellation result can help there. The small-row contour and the Gram length bind.
  - The contour is local-compensation convergence, not structural. On w = ½ it needs only z > ¼, and with z_c = ¼ the model has no wall left.
  - Past that, ½ needs h ≥ 3: theta rows three times the scale. The geometry and the small rows (h ≤ 75l_y/26) cap h near 2.
- *z₀*: the n = 2 theta (z₀ = 1/4, Kohnen/half-integral weight) clears the walls in this model, but it has no Gauss-sum squarefree coefficients (§4a, §4f). φ and quintic options give z₀ = 1/10 (§4a).

**Reading.** In this architecture three things stand between 7/8 and ½, in order:
1. cross-row cancellation, to get under 5/6;
2. cancellation beyond the Gauss-sum bias, or a z-contour nearer ¼, to get under 3/4 and 0.70;
3. theta rows of length 3 instead of about 1.

The thesis's Krein/Ward picture names the first exactly: rows cancel in ± pairs, the Ward/Eisenstein bias stays. Its strength is the bias exponent 5/6, which buys 3/4. That would be a large improvement on 7/8 if the cancellation could be proved.

## 4l. The 5/6 wall against OpenAI's unconditional first moment (2026-10-20)

`preprints/An-unconditional-first-moment-for-cubic-Gauss-sums-September-25-2026` (OpenAI) proves Patterson's conjecture without GRH:
- Σ_{Nπ≤X} G(π) ~ (6/5)c_* X^{5/6}/log X, with cancellation for every fixed angular mode (π/|π|)^ℓ, ℓ ≠ 0.
- So the Gauss-sum bias exponent 5/6 used for κ in §4k is a theorem.

Their mechanism is the Wick-covariance shape (second moment minus coherent mean). Poisson's cube frequencies produce the theta model, and corrected dispersion subtracts it (Prop. `dispersion`):

  Σ_a μ²(a) W_A(a) |F_u(a) − c_* Ḡ(a) N(a)^{−1/6} S(u)|² ≪ 𝒬 L^{−K},  F_u(a) = Σ_b β_b G(b) χ̄_b(a).

It needs β to be a smooth convolution of prime sequences with a Siegel–Walfisz property. But 𝒬 = AB·H^{1/3} = A^{2/3}B^{5/3}, which is Heath-Brown's (AB)^{2/3}·B term itself. The saving is a power of log X, not a power of X. That suffices for an asymptotic at the bias scale, but it changes no exponent:
- c_M stays ½: the double copy is still charged twice;
- κ stays 1: there is still no power-saving cancellation across rows.

The quasi-RH high side's rows also carry 1/L(s, ηχ̄_u) near zeros, which this dispersion does not cover.

**Status of the 5/6 wall.** Getting under it needs a *power-saving* corrected dispersion: a signed sum over the Poisson rows that is U^{κR} with κ < 1 after the theta model is removed. The thesis's Krein/Ward reading names its natural strength, κ = 5/6 (only the bias survives), which would give 3/4 (`ceiling_bias_any_contour`). No unconditional result in the literature or in OpenAI's releases supplies a power saving here. OpenAI's own first-moment paper gets log savings; Dunn–Radziwiłł get the same shape under GRH.

## 4m. A power-saving corrected dispersion, and the de Bruijn–Newman ladder (2026-10-20)

**Shape of the needed estimate.** Expand each row's inverse 1/L(s, ηχ̄_u) as its truncated inverse Σ_n μ(n)η(n)χ̄_u(n)n^{−s}, the detector's M_u. Reflect the numerator L(w, χ_u); that brings in its root number, essentially the Gauss sum G(u). The high-side row sum is then Σ_n a_n F(n), with F(n) = Σ_u w_u G(u) χ_u(n). That is the first-moment paper's F_u(a), with the rows u as the b-variable. The 5/6 wall therefore needs

  Σ_n |F(n) − c_* Ḡ(n) N(n)^{−1/6} Σ_u w_u N(u)^{−1/6}|² ≪ (Heath-Brown's term) · X^{−η′},  η′ > 0,

a *power-saving* corrected dispersion over the Poisson rows.

**Can the theta subtraction plus structure give a power?** Mostly yes; the log loss sits in one input.
- In OpenAI's first-moment paper the noncube frequencies and both exceptional configurations already give powers (Prop. `dual`: Y^{7/3−η}, unconditional, for prime convolutions).
- The only log-only input is (SW): sums of β against nonprincipal cubic Hecke characters of log-power conductor and height.
- A zero-free half-plane Re s > θ for those L-functions makes (SW) a power B^{θ−1}. OpenAI's own theorem supplies θ = 7/8 for every finite-order Hecke character over ℚ(ω), with target-independent margins.
- So an unconditional power-saving corrected dispersion, with saving about min(η, c/8), looks reachable by this bootstrap. [I: every (SW) use and its uniformity in conductor would have to be re-checked.]

**Where it stops: selection.** The 5/6 wall comes from bins at δ → 0, where every row has zeros. The detector's bins are selections of rows by their zeros, and a selection indicator is not a smooth or prime-convolution weight, so the structure the dispersion needs is gone exactly where the wall is.
- Unselected sums over all rows are possible only on lines where every 1/L is holomorphic, i.e. Re s > 7/8 by OpenAI's theorem. Those bins are empty anyway.
- So getting under 5/6 needs cancellation over rows weighted by their zero data near the line. That is a ratios / negative-moment statement for the sextic family, not a dispersion on structured coefficients.

**The de Bruijn–Newman ladder (Lean, both trees).**
- Fork (Lean 4.34.1), `OAI/Bridge/DeBruijnLadder.lean`: `zeros_near_line` gives |Re ρ − ½| ≤ 3/8 for every nontrivial zero. It uses OpenAI's actual `zeta_nonzero` and the functional equation (`riemannZeta_one_sub`), with no hypothesis and only the standard axioms.
- Thesis tree (Lean 4.28), `RHClose/OpenAIStrip.lean`: `lambda_le_openai` takes that strip and gives Λ ≤ 9/128 through `LambdaWeld.lambda_le_of_zeros_near_line`. The tree's own unconditional bound is 1/8 = 16/128. In Rodgers–Tao normalization this is Λ_RT ≤ 9/32, weaker than the numerical 0.2, but it uses no computation. `rh_of_half_strip` closes the ladder at Δ = 0.
- The ladder θ ↦ (θ − ½)²/2: 7/8 ↦ 9/128, 5/6 ↦ 1/18, 3/4 ↦ 1/32, ½ ↦ 0 = RH.

## 4n. The photon line and the zero side, against the 5/6 wall (2026-10-20)

Search: all of `thesis_final` (`.lean`, `.md`, `.sage`, `.py`) for photon line, Ward centering, negative moment, ratios, 1/L′(ρ), Gonek/Hejhal, mollifier, reciprocal, and zero-weighted sums. Files read:
- `RHClose/PhotonLine`, `PhotonWardCentering`, `RicciPhotonProjection`;
- `RHClose/MixedWeilBridge`, `MixedMellinControl`;
- `RiemannHypothesis/ZeroSideSwap`, `AnnihilatorTail`;
- `RH_THEORY_2026-09-03.md` §6.

| thesis piece | what it is | in OpenAI's argument |
|---|---|---|
| `PhotonLine` | L(σ₁, s) = ζ(s)ζ(s−1), Fricke-symmetric about Re s = 1; RH ⇔ its zeros sit at Re s ∈ {½, 3/2} (`photon_zeros_iff_rh`) | the principal row u = 1, with scalar factor ζ_F(6z)ζ_F(w)/L(s, η): the signal |
| `PhotonWardCentering` | removes the Ward line exactly by retuning only the identity coefficient, before squaring | the principal-row extraction, and the corrected dispersion's theta-model subtraction. Already done in both OpenAI papers |
| Weil zero side (`MixedWeilBridge`, `ZeroSideSwap`, `MixedMellinControl`) | explicit formula for ζ with windows: zero-weighted sums equal prime sums | lifted to the sextic family, it turns zero-weighted row sums into Σ_p Λ(p)ĥ Σ_u χ_u(p), where orthogonality over rows applies. That gives row *counts* (a zero δ/2 off the line weighs conductor^{αδ/2}), i.e. a better R(δ) for δ > 0 |

None of these reaches the 5/6 wall. There δ → 0: every row has zeros on the line, a zero on the line has weight 1 in any explicit formula, and the cost is the number of rows times the size of each row's contribution. Nothing in the tree treats sizes or phases of 1/L (or 1/L′(ρ)) across a family: the searches for negative moments, ratios, Gonek/Hejhal and mollifiers found only ζ-alone PNT material and Pólya/Hejhal partial sums of Φ.

**The concrete target this leaves.** Without detector selection, the row contributions on a line near ½ are Möbius sums twisted by χ_u (Perron on 1/L(s, ηχ̄_u)) times the reflected numerator's root number G(u). Their sum over rows is Σ_n μ(n)·F(n), with F(n) = Σ_u w_u G(u) χ_u(n): a **Möbius-weighted corrected dispersion**. Its shape is the first-moment paper's with Λ replaced by μ:
- Type I through Dunn–Radziwiłł's unconditional level Voronoi;
- Type II through the corrected dispersion, with the power-saving (SW) bootstrapped from OpenAI's 7/8 (§4m).

What it would still need is control of 1/L off its Dirichlet-series range, i.e. a mollifier mean square for the sextic family near ½. [I throughout; nothing here is proved.]

**Every RHClose route against OpenAI's 7/8** (traced from the `RHClose.lean` module index and the modules it names, 2026-10-20):

| route (modules) | kind | what OpenAI's 3/8 strip gives it | what the close still needs |
|---|---|---|---|
| de Bruijn–Newman (`DeBruijnStrip`, `LambdaClass`, `LambdaWeld`, `NewmanGeneral`) | ladder | **Λ ≤ 9/128** (`OpenAIStrip.lambda_le_openai`), down from 1/8 | Λ ≤ 0 |
| Casimir hub (`CasimirHeat`, `CasimirHub`) | ladder | **Casimir level 7/64** (`openai_casimir_level`), against the floor ¼ = 16/64 | the floor; ↔ PolyaGap ↔ SharpGap ↔ ground energy ≥ 0 ↔ ArchDominance |
| wave door (`WaveDoor`, `DeBruijnBudget`, `PhaseDoor`) | ladder | ξ(s−a) + ξ(s+a) real-rooted for a ≥ 3/8 (de Bruijn's averaging on the strip class) | all a > 0 |
| Möbius door (`MoebiusDoor`) | door | none directly; OpenAI's inverse polynomials are its twisted, rows-averaged form | MertensSqrt (RH-strength) |
| photon line / Ward (`PhotonLine`, `PhotonWardCentering`, `HeckeLOperator`) | equivalence / centering | the principal row u = 1, already extracted by OpenAI | — |
| Weil zero side (`Core`, `MixedWeilBridge`, `ZeroSideSwap`) | equivalence | family form gives row counts R(δ), δ > 0 | positivity for all windows |
| golden / octant / three-colour / Krein / horizon trace (`ThreeColorHalfClose`, `GoldenHorizonTraceClose`, `KreinColorHalves`, …) | conditional close | nothing: they do not consume a strip | two cofinal second-moment limits, the JL weld, the packet-to-covariance identity |
| Banach closure (`BanachResidualClosure`) | conditional close | nothing: OpenAI's argument has no level-to-level contraction | a contraction κ < 1 between golden rungs |

So every ladder moves by exactly OpenAI's strip and every conditional close still needs its own input. In every language the remaining distance is the same: strip 3/8 → 0, Λ 9/128 → 0, Casimir 7/64 → ¼.

## 4o. OpenAI's architecture forced to ½, in Lean (2026-10-20)

Traced top-down:
- `zeta_nonzero` → `zeta_of_certified` → `zeta_of_chosen_moments` → `HeckeCommonProbe.UniformCommonProbe`;
- then `common_probe_of_chosen_moments` → `sourceCorrection` / `globalClosedCorrection` → `unramifiedClosed` → `markedFactor`.

The whole proof funnels through one Prop. File: `OAI/Bridge/ForceHalf.lean` on `thesis-bridge`, uncommitted. Every theorem prints only the standard axioms.

| theorem | content |
|---|---|
| `uniformCommonProbe_iff` | OpenAI's `UniformCommonProbe` is exactly `UniformCommonProbeAt (7/8) (−11/16)` |
| `nonzero_of_probe_bounds_at` | their probe-to-nonvanishing step at any ½ ≤ θ ≤ 7/8, via `Socket.nonzero_of_common_signal_at` |
| `beta_le_of_probe_at`, `zeta_ne_zero_of_probe_at` | everything after the contract, at any ½ ≤ θ ≤ 7/8 |
| **`rh_of_probe_half`** | `UniformCommonProbeAt (1/2) c` gives ζ(s) ≠ 0 for Re s > ½ |
| `openai_through_chain` | sanity: OpenAI's theorem re-derived through the parametric chain |
| `marked_plus_D_eq`, `coordR_principal` | the Euler correction's marked part is linear in R = A·Q^{3−6x} |

**The one hole, clause by clause, with OpenAI's own objects** (χ = η with the primes of S removed, H = `sourceCorrection`, J = `F.probe`):

| clause of the ½ contract | holds for OpenAI's objects when | reason |
|---|---|---|
| mask | always | `excludePrimes_mask` |
| H analytic, ‖H − 1‖ ≤ ½ | Re s > 2/3 by absolute convergence (proved for 7/8); fails at ½ | R = A·Q^{3−6x} enters the defect linearly (`marked_plus_D_eq`); at Re s = ½, ‖R‖ = ‖A‖ and 1/(1 − R) is not controlled |
| low bound J = O(x^{θ+c+ω}) and high bound | θ ≥ 0.874957 (exact, §4i); any design in the family needs θ ≥ 5/6 with rows bounded one by one (`Ceiling.ceiling_rowwise`) | the row-count / floor walls of §4k |

So forcing the architecture to ½ leaves exactly one hole, `UniformCommonProbeAt (1/2) c`, and none of its clauses can be filled with OpenAI's objects. Two parts would have to be replaced:
1. the Euler correction, whose cube completion breaks at 2/3;
2. the probe J itself, whose floor bin breaks at 5/6.

**The Euler clause, filled down to 2/3** (`OAI/Bridge/EulerClauseTheta.lean`, `OAI/Bridge/ProbeOnly.lean` on `thesis-bridge`, uncommitted; standard axioms only):
- `unramifiedClosed_theta_bound`: OpenAI's local Euler factor at the principal point has defect ≤ 240·N(P)^{−γ(θ)}, with γ(θ) = min(6θ − 3, 1 + θ), for every 2/3 < θ ≤ 1 and Re s ≥ θ. Their own bound is the 7/8 case.
- `globalCorrection_theta_bound`, `globalCorrection_theta_analytic`: for any exclusion set meeting the θ-tail budget (`TailTheta`), the global correction has ‖H − 1‖ ≤ ½ and is analytic on Re s > θ.
- `exists_theta_cutoff`, **`euler_clause_theta`**: any of OpenAI's `SourceExclusions` sets, enlarged by the small primes, stays a `SourceExclusions` set and carries the Euler clause on Re s > θ.
- **`contract_of_probe_bounds`, `zeta_ne_zero_of_probe_bounds`**: for 2/3 < θ ≤ 7/8, OpenAI's whole contract at θ, and hence ζ(s) ≠ 0 on Re s > θ, follows from the two probe bounds alone (`ProbeBoundsAt`).

So the Euler correction is no longer a constraint anywhere above 2/3. Below 7/8 the remaining wall is only the probe (low and high bounds, §4k).

**A mollified floor bin, tested** ([`mollified_floor.py`](review_checks_2026-10-19/openai_quasi_rh/mollified_floor.py), the §4k model):
- Rows in the floor bin (zeros only up to a = ½ + δ_f/2) are almost all rows. So a mollifier plus orthogonality could plausibly give them cross-row cancellation κ_f < 1.
- The model gives that cancellation to the floor bin only. Bins above the floor are still counted row by row (κ = 1).

| row counts above the floor | κ_f = 1 | κ_f = 5/6 | κ_f = ½ | best floor δ_f |
|---|---|---|---|---|
| OpenAI's | 0.850 | 0.850 | 0.850 | 0.02 (raising the floor only hurts) |
| density hypothesis | 0.842 | 0.838 | 0.829 | 0.4 |

A mollified floor alone buys at most about 0.01. The binding bins sit just above the floor: rows with a zero slightly off the line, few in number but each paid in full. Getting meaningfully below needs either cancellation inside zero-selected bins near the line, or row counts R(δ) better than the density hypothesis for small δ. Both are statements about zeros near the line of the same strength as the goal.

**The teeth, against the probe** (read 2026-10-20):
- notes: `GOLDEN_TOOTH_RESOLVED_CARRIER`, `PRESSURE_TOOTH_ESTIMATE`;
- Lean: `ToothResolvedCarrier`, `GoldenPrimeToothWeight`, `PressureToothEstimate`, `CombBound`, `PaymentTeeth`, `PinningWire`.

The teeth are the prime-power terms (Λ(n)/√n)(d I − T_n) of the explicit formula, in three strands:
1. the tooth-resolved carrier: finite ⅛ positivity proved without Deligne; RH from two open cofinal limits;
2. the pressure solve: the same two limits open;
3. Connes §6.6(i) pinning: the residual "Σ relative tooth size = O(1/log λ)" not closed; `PaymentTeeth` has 2 `sorry`s marked STUCK.

All three are routes to Weil/Pólya positivity for ζ itself.

Carried to OpenAI's family, the teeth become Σ_p Λ(p)ĥ Σ_u χ_u(p), and orthogonality over rows gives zero counts R(δ) ≤ 1 − cδ. For one-level-density support α, c ≈ α/2 [I]. What c and floor cancellation κ_f buy (`mollified_floor.py teeth|both`):

| floor cancellation κ_f | c = 1 (DH) | c = 2 | c = 5 |
|---|---|---|---|
| 1 (none) | 0.842 | 0.842 | 0.842 |
| 5/6 (bias) | 0.838 | 0.808 | 0.767 |
| ½ or 0 | 0.829 / 0.821 | **0.740** | 0.740 |

Better counts alone stop at 0.842 (the floor binds), and floor cancellation alone stops near 0.83. Reaching about 0.74 needs both together: square-root floor cancellation and counts twice as strong as the density hypothesis (c ≥ 2, i.e. support α ≥ 4). At that point the next wall is the theta-row cap (h ≈ 1.93, §4k). Family supports this large are far beyond what is known for any family. So the teeth, used as zero counts, do not move the probe's wall. Their own route (the two cofinal limits) is a separate, direct route to RH.

**The teeth fit, in OpenAI's Lean** (`OAI/Bridge/TeethFit.lean` on `thesis-bridge`, uncommitted; standard axioms only). `TeethDesign` is OpenAI's full constraint system: low side with both moment losses, small rows, Gram length, prime supply, the floor bin at δ_f with cancellation κ_f, and every bin above it with counts max(0, 1 − cδ). Exact LP values at δ_f = 1/5: both inputs 2455/3328 ≈ 0.738; floor only 5/6; counts only 37/42.
- `teeth_fit_three_quarters`: with κ_f = ½ and c = 2, the system holds at σ₀ = 3/4 (l_x = 1/3, l_y = 2/3, ℓ = 25/24, h = 41/24).
- `floor_only_bound`: with c = 1 (density-hypothesis counts), σ₀ ≥ 5/6.
- `counts_only_bound`: with κ_f = 1, σ₀ ≥ 37/42.

## 4p. The tree's Euler connections against the ½ contract (2026-10-20)

Search: every `.lean` under RHClose, RiemannHypothesis, ClassicalRH, FLTPort and Architect for Euler product/factor (20 modules), plus the markdown in ch14/ch16. All the Euler modules were read, and the strip-reaching ones traced to their hypotheses:

| module | Euler content | status in the tree |
|---|---|---|
| `RHClose/HeckeLOperator` | L(s) = Σ T_n n^{−s} = ∏_p (I − T_p p^{−s} + p^{1−2s})^{−1}; photon line `heckeL_photon_zeta` = (1−N^{−s})(1−N^{1−s})ζ(s)ζ(s−1) | proved, for Re s > 2 |
| `RHClose/FrobeniusTrace` | Frobenius companion; the Newton identity as the local log-derivative (prime side of Weil) | proved, finite identities |
| `ClassicalRH/EulerTransfer` | per-level Ihara nonvanishing → `zeta_ne_zero_in_strip` | **assumes `EichlerSelbergHypothesis` := ζ(s)ζ(s−1) ≠ 0 for ½ < Re s < 1**; `KestenMcKay.lean` calls it "RH-equivalent", the connecting step "still-open mathematics" |
| `ClassicalRH/WeilExplicit` | prime sieve (Ihara factors nonvanishing for Re s > ½) plus explicit formula plus Li | 3 axioms: `weil_explicit_formula`, `li_criterion`, `ramanujan_dominance_implies_li_positivity` (the open step) |
| `RiemannHypothesis/PrimonGasLeeYang` | finite fermionic gas ∏(1 + p^{−s}) has all zeros on Re s = 0 | proved; `lineShift_iff_rh` (RH is the shift to ½ in the limit) is an equivalence |
| `RHClose/AutomorphicScattering` | Ramanujan Ihara circle transported to Re s = 3/4 | the wedge 3/4 < Re s < 1 is "the missing global assertion"; the file notes that ordinary Euler products "cannot converge even pointwise" there |
| `GoldenPhotonProduct`, `DirichletCancel`, `OnoSaad`, `Routes/HeckeOperator` | photon product (Re s > 2); Λ determined by σ₁; trace formula | proved, or with axioms/sorries (OnoSaad, Routes: 3 + 3) |

`proof.md` l. 13405 (July) called the per-level-to-ζ transfer "a CLASSICAL theorem (Eichler 1955, Selberg 1965)". The later audit in `KestenMcKay.lean` (2026-07-06/08) re-diagnosed it: the 1955 trace formula is a finite Hecke-trace identity, and the transfer to ζ(s)ζ(s−1) ≠ 0 in the strip is the open step, now an explicit hypothesis.

**Against the ½ contract.** The local Euler data the tree controls (Ramanujan for every Ihara pencil, the photon line, the Frobenius traces) is per prime. The contract's two hard clauses are global: an Euler correction convergent to ½, and a probe bounded at ½. Every Euler route in the tree reaches the strip only through `EichlerSelbergHypothesis`, `ramanujan_dominance_implies_li_positivity` or `lineShift_iff_rh`, and each is RH-strength. So the tree does not fill `UniformCommonProbeAt (1/2) c`. It reaches the same wall by a parallel door.

## 4q. The ch9 CM motive and the ch11 Ihara determinant against the probe (2026-10-20)

**Sources read.**
- Ch9: the C2 cubic fourfold's Ω-motive f(ψ²₂₇) ∈ S₃(Γ₀(27)), with CM by ℚ(√−3), "the j = 0 cell". The C4 elliptic sector f₄,₆ = (η₁η₂η₃η₆)², the L-function of a rigid CY3 (B₃, C₃ via L(f,2); E₅ₐ via L(f,4)).
- Ch11: det(I − uB) as a Bowen–Lanford Euler product with nonnegative prime flip-orbit counts, and the Ihara pencil as the Grassmann determinant of the doubled Satake spectrum.

**Lean traced.**
- Per level: `ClassicalRH/IharaZeros`, `RamanujanBound`, `HasseBound`, `PerLevel`, `Framework/Riemann/GraphRH`. These prove that every Ihara root lies on |u| = 1/√q, given the Deligne/Hasse bound.
- Transfer to ζ: `EulerTransfer.zeta_ne_zero_in_strip` needs `EichlerSelbergHypothesis`, and `GeometricRH` needs the axiom `geometric_prime_sieve`. These are the same RH-strength inputs as in §4p.

**The link to OpenAI.** ψ₂₇ is the Hecke character of the Fermat cubic (27a). At a split prime its Frobenius is the cubic Jacobi sum J(χ,χ) (Ireland–Rosen §8.3; not formalized). OpenAI's probe runs on the cubic Gauss sum g(χ) over the same field. The fork's `OAI/Bridge/MotiveLocal.lean` proves (standard axioms only):
- `gauss_cube`: g³ = #F · J(χ,χ). `openai_gaussScalar_cube` proves the same for OpenAI's `gaussScalar` at a prime modulus. So the motive's Frobenius is g³/N, and the Ω-motive's is J² = g⁶/N² (`omega_frobenius`).
- `jacobi_norm_sq`, `motive_roots_on_circle`, `ihara_discriminant_nonpos`: ch11's per-level RH for this motive, with roots on |u| = 1/√N. It follows from OpenAI's Gauss norm alone, with no Deligne hypothesis.
- `gauss_cube_mulShift` and `gauss_mulShift_ne`: **the motive forgets the frequency.** Shifting the additive character by a unit a moves g by the phase χ(a)⁻¹, and g³ does not move.

**Verdict.** No fit for the probe. The probe rows and the sixth-power amplification are built on the phase χ(a)⁻¹, and the metaplectic cube root behind the κ bias lives in that phase. The cube erases it. ψ₂₇ also has infinity type, so L(ψ₂₇, s) is not in OpenAI's `Character` family, which has finite order and is trivial on units. Its zeros are a separate open problem of the same strength. ch11's nonnegative orbit counts give Landau-type positivity, but the only real-axis singularity that positivity locates is the pole. What the motive does give is per-prime RH, and §4p already shows that per-prime data does not reach the global clauses.

## 4r. The motive is the Euler clause's 2/3 wall (2026-10-20)

§4q tested whether the motive could feed the probe. This section tests the Euler correction instead. There the fit is exact. The fork's `OAI/Bridge/MotiveEuler.lean` proves the following (standard axioms only):

- **`unramifiedClosed_motive`.** At an unramified prime, OpenAI's local correction (at v = w = 1, z = 1/6) factors exactly as E_𝔭(s) = (1 − N⁻²) · (1 − R)⁻¹ · [1 − N⁻¹(R − D)/(1 − D)], where R = A·N^{3−6s}, D = η·N^{−s} and A = conj(p/|p|)⁶·η(p)⁶ (`actualAPhase`).
- **`actualAPhase_unit`.** A depends only on the ideal, so λ(𝔭) = (p/|p|)⁶ is an unramified Hecke character of ℚ(ω) with infinity type 6. Classically λ is the unitarized ψ₂₇⁶, the sixth power of the ch9 CM character, which is the cube of the Ω-motive's ψ². So ∏(1 − R)⁻¹ = L_S(λ̄η⁶, 6s − 3), the motive's Hecke L-function at w = 6s − 3.
- **`residual_bound`, `residual_summable`, `walls`.** The bracket's defect is at most 4·N^{−min(6θ−2, 1+θ)}, which is summable for every θ > ½. The motive's factor alone stops converging at 6θ − 3 = 1, i.e. θ = 2/3. **So OpenAI's 2/3 is the edge Re w = 1 of the motive's critical strip, and everything else in H converges absolutely down to ½.**
- **`nonzero_of_probe_bounds_motive`.** OpenAI's detector uses ‖H − 1‖ ≤ ½ only above 7/8, plus H(ρ) ≠ 0 at the zero it detects.
- **`PrimitiveContractMotive`, `contractAt_imp_motive`, `rh_of_probe_motive_half`.** The loosened contract asks for exactly those two things, so H = L(λ̄η⁶, 6s−3)·G is allowed. OpenAI's form implies it, and the loosened contract at ½ still gives RH.

**What changes below 2/3.** The Euler clause is no longer a convergence problem. It becomes one no-common-zero condition: L(λ̄η⁶, 6ρ − 3) ≠ 0 at each zero ρ of L(η, ·).
- Re ρ > 2/3: automatic, since Re w > 1.
- 7/12 < Re ρ ≤ 2/3: Re w ∈ (½, 1]. GRH for the motive's Hecke L-functions covers this; unconditionally there is only Hecke's log zero-free region at Re w = 1.
- Re ρ = 7/12: the motive's own critical line, where coincidences are not excluded even under GRH.
- ½ < Re ρ < 7/12: the reflection of (7/12, 2/3) under the motive's functional equation.

**Not done.**
- Hecke's entire continuation of L(λ̄η⁶, w) is classical and is not in Lean.
- The `tprod` analyticity of the residual below 2/3 is not written out; it follows from `residual_summable` as in `EulerClauseTheta`.
- The probe clauses below 2/3 are untouched; they remain the binding wall (§4o).
- Next lever, untested: z = 1/6 is a design choice (the theta gain z₀). With z free, the motive sits at w = 6s + 6z − 4, and since zeros are discrete a nearby z avoids any given coincidence. The cost to the probe of moving z off 1/6 has not been computed.

## 4s. The 583/832 floor, constraint by constraint, and the small-row contour moved in OpenAI's Lean (2026-10-20)

**Exact LP** (`levers_core.sage`, `levers.sage`, `levers2.sage`, `exact.sage`, `kappa.sage`). This is the floor-bin system of `Ceiling.lean`: low side, `M − 1` penalty, small rows `h(z_c − z₀) ≤ l_y/2`, Gram `l_y ≥ (11/6)b`, supply, plus the high side at cross-row cost κ. The full binned system (`TeethFit`) has not been re-run.

| change, one at a time | floor (κ = 0) |
|---|---|
| none | 583/832 ≈ 0.701 |
| drop supply | 583/832 (not binding) |
| drop Gram, or Gram constant anywhere in [0, 11/6] | ≥ 47/78 ≈ 0.603 (never ½) |
| low-side Gram cost b/12 → 0 | ≥ 0.6695 (never ½) |
| small-row constant z_c ≤ 14/51 ≈ 0.2745 | ½ |
| penalty coefficient < 249/832 ≈ 0.299 | ½ |
| theta gain z₀ ≥ 221/825 ≈ 0.268 | ½ |

The κ-dependent wall stays. With z_c ≤ 14/51:
- κ = 1 (rows bounded one by one, OpenAI) gives 5/6;
- κ = 5/6 (the Gauss-sum bias) gives 3/4;
- any κ < 5/6 (at z_c = 7/40) gives ½.

The ½ points are reached along rays with h → ∞ (very long rows), which the binned system may still block.

**Where OpenAI's 17/50 comes from, traced in their Lean.**
- `continuedCorrection_first_boundary_*` → `unramifiedProduct_first_neighborhood_analytic_*` (27/80) → `unramifiedClosed_first_neighborhood_bound`.
- There, 27/80 is used in `hR : ‖R‖ ≤ Q^(−211/200)` (and the matching `hV`). With `x.re ≥ 101/200` this holds exactly when z.re ≥ 27/80. 17/50 is that rounded up.
- The finite ramified part (`ramifiedCorrection_first_analytic_z`) separately needs z.re > 1/3.

**Moved in the fork** (`OAI/Bridge/LowContour.lean`, standard axioms, no sorry):
- `coordR_bound_sharp`: their R bound is false below 27/80.
- `unramifiedClosed_mul_one_sub_R`: their local factor times (1 − R) equals an explicit residual. Found by computer algebra and proved by `field_simp; ring`.
- `residualClosed_low_bound`: the residual satisfies their own per-prime bound `240·Q^(−1−min ε 1/50)` for every z.re ≥ 7/40. The R·W² term is controlled by the coupling `x.re + w.re ≥ 1 + ε`.
- `residualProduct_analytic_z`: the residual product is analytic on Re z > 7/40, with their `FirstTail`.
- `unramifiedProduct_eq_mul`: on their region, their product equals residual product × motive product ∏(1 − R)⁻¹.
- `unramifiedProduct_continues_low_z`: their unramified product continues from Re z > 27/80 to Re z > 7/40, given `MotiveContinuation`. That hypothesis is the analytic continuation of ∏(1 − R)⁻¹ = L_S(λ̄η⁶, 6x + 6z − 4), which is Hecke's theorem for a character of infinity type 6 (classical, not formalized).

**Still open on this route.**
1. `MotiveContinuation` in Lean (Hecke).
2. The ramified finite part below 1/3.
3. The small-row tail estimate on the lower contour: it needs bounds, not just analyticity, and the motive L-function grows polynomially in height there.
4. Re-running the binned system at z_c = 7/40.
5. Cross-row cancellation strictly better than the Gauss-sum bias (κ < 5/6). With the contour moved, this is the input that separates 3/4 from ½ in the floor-bin model.

## 4t. The teeth with the moved contour: 29/40, and the new wall (2026-10-20)

`teeth_contour.sage` and `teeth_bind.sage` solve the full binned system of §4o (`TeethFit`) exactly, with the small-row contour z_c as a parameter. `OAI/Bridge/TeethContour.lean` proves the results (standard axioms).

| inputs | z_c = 17/50 (OpenAI) | z_c = 7/40 (§4s) |
|---|---|---|
| κ_f = 1, c = 1 | 128/153 ≈ 0.837 | 128/153 |
| floor only (κ_f = ½, c = 1) | 5/6 | 5/6 |
| counts only (κ_f = 1, c = 2) | 128/153 | 128/153 |
| **both teeth** (κ_f = ½, c = 2) | **2455/3328 ≈ 0.738** (`teeth_fit_openai_contour`; §4o had 3/4) | **29/40 = 0.725** (`teeth_fit_low_contour`) |
| κ_f = 1/3 or c = 3 | 2455/3328 | 29/40 |

**The new wall (`teeth_wall`).** σ₀ ≥ 29/40 holds for every contour z_c, every floor cancellation κ_f, every floor δ_f ≤ 5/6 and all counts c ≥ 6/5. It follows from five constraints: the low side, the M − 1 penalty, the marked-moment loss (1 + ℓ − 2M)/8, the Gram length, and the top bin δ = 5/6.

At the 29/40 optimum the floor and the small rows are slack. Any one of these alone reaches ½:
- dropping the marked loss;
- dropping the penalty;
- dropping the bins;
- cutting the marked coefficient from 1/8 to 1/24;
- cutting the penalty coefficient from ½ to ¼.

So after the contour move, the teeth inputs are no longer the bottleneck. The next targets are OpenAI's marked inverse moment and the row-moment penalty.

The marked lemma (paper l. 9250, Lemma "Marked inverse moment") has length conditions r + 2z ≤ m − c₁ and 2r + 8z ≤ 3m − c₂. Its proof averages a fourth-power residue symbol through two masked Poisson steps. The design's 1/8 has not yet been matched variable by variable to that lemma.

## 4u. Correction: the design's 1/8 is the row-norm loss, and the true wall is 31/36 (2026-10-20)

**The match.** The design's marked loss is not Lemma marked's 8z.
- Lemma marked enters only the high side, as the inverse capacity z_M(r) = (1 − r)/2 (paper l. 15180, i.e. c_M = ½). Its second condition 2r + 8z ≤ 3m binds only when r < ½.
- The low-side 1/8 is the completed-row norm `lem:probe-row-norm` (eq. 5.4), halved by Cauchy–Schwarz. That norm comes from `lem:reflected-energy` (eq. 4.6). The proof (eq. 5.3 and the lines after it) gives energy ≤ M' + (1 + ℓ' + 2z_a − 2M')/4, where z_a is the active mark length, and it bounds z_a ≤ ℓ'.
- The 1/4 is the kernel saving T_d/4 in the hybrid branch u = (v + z_a)/3 of eq. (4.7), which is the cubic large-sieve term.

**The error.** §4o's `TeethDesign` (and with it §4s's levers and §4t's `TeethContour.Design`) used (1 + ℓ − 2M)/8, which amounts to z_a = 0. The paper's bound at the empty rescaled subset is (1 + 3ℓ − 2M)/8. With that term:

- **`TeethContour.low_side_wall`** (Lean, standard axioms) proves σ₀ ≥ **31/36** from the low side, the M − 1 penalty and the row-norm loss alone. No high-side input enters: not floor cancellation, not counts, not κ, and not the small-row contour. It is attained at l_x = 5/16, l_y = 11/16, ℓ = 1/3, h = 49/48.
- OpenAI's own geometry (l_x = 17/48, l_y = 23/48, ℓ = 1/6, h = 13/16) gives exactly 7/8 under either form (`openai_geometry_low`).
- `corrected.sage`: every input set (OpenAI-like, teeth, perfect) gives 31/36 at both contours.

**Therefore the following hold only conditionally on proving the row norm with z_a = 0:**
- §4o `teeth_fit_three_quarters` (3/4);
- §4s's "½ reachable" levers (z_c ≤ 14/51, penalty < 249/832, z₀ ≥ 221/825);
- §4t's 2455/3328 and 29/40.

The Lean theorems are correct as stated, but their `Design` has the optimistic term. The motive continuation of §4r–§4s (`LowContour`) stands, and it does not move 31/36.

**What the wall needs** (`za.sage`; loss (1 + (1 + 2θ)ℓ − 2M)/8 with θ = z_a/ℓ'):

| θ | OpenAI inputs | teeth inputs |
|---|---|---|
| 1 (paper) | 31/36 = 0.861 | 0.861 |
| 3/4 | 0.850 | 0.850 |
| 1/2 | 0.837 | 0.833 |
| 1/4 | 0.837 | 0.806 |
| 0 | 0.837 | 0.738 (0.725 with z_c = 7/40) |

So the teeth inputs only begin to matter once the active marks cost less than half their length in the row-norm large sieve.

**Motive test at this source.** The z_a term is the cubic large sieve over the marked slot phases, χ_p(m) and the dual cubic Gauss sums. The ch9 motive is the cube of those phases (`MotiveLocal.gauss_cube`, `gauss_cube_mulShift`): cubing sends every cubic residue symbol to 1 and the Gauss sum to N·J. So it is blind to exactly the phases this large sieve measures, and it cannot lower θ. Heath-Brown's (MN)^{2/3} term, which produces the (v + z_a)/3 branch, is sharp in general under GRH (Dunn–Radziwiłł). A lower θ would have to come from the probe's own structured slot coefficients (η(p) on prime slots), not from a general large sieve.

## 5. Thesis Lean against the slot

- **The same slot in RHClose.** `RHClose/MoebiusDoor.lean` (`rh_of_mertensSqrt`) uses the same Mellin-continuation mechanism and the same Mathlib lemmas as OpenAI's `Continuation.lean`, with Mertens' M(x) as the probe at θ = ½. Its input `MertensSqrt` is classically equivalent to RH, and nothing in the tree supplies it.
- **Doors.** Of 42 RH doors in `RHClose/`, only `MoebiusDoor` has the slot's shape. The rest need positivity (Weil windows, Pólya gap, ground energy), real-rootedness or Λ ≤ 0.
- **Terminals.** Of the 118 terminals in `rh_terminals_2026-09-27.txt`:
  - 87 need positivity or transport, which no zero-free region supplies;
  - 20 assume ζ ≠ 0 on Re s > ½ via `EichlerSelbergHypothesis` (`KestenMcKay.lean:736`), `geometric_prime_sieve` (`GeometricRH.lean:153`) or `sigma_localization_from_resolvent`. OpenAI covers their 7/8 < Re s < 1 part.
- **Lévy energy.** `LevyEnergy`/`LevyBilinear`/`LevyFloor` give W_x = 2M₀² + E + C_x + (k(0) − 2S_x)‖g‖² with E, C_x ≥ 0, a lower-bound positivity identity. OpenAI's binding step needs upper bounds on Dirichlet-polynomial moments (row counts), so it does not plug in as stated.

## 6. What OpenAI's theorem gives the thesis

- `WaveClose.stripApprox_lt_half` (Target 2): Δ = 3/8 via `XiStripApprox.stripApprox_Xi_line_of_bound`. Target 1 still needs Δ = 0.
- Through `CasimirHeat.heat_time_to_floor` / `LambdaWeld.lambda_le_of_zeros_near_line`: Λ ≤ 9/128 in thesis units (9/32 Rodgers–Tao). This beats the kernel-proved ⅛ but is weaker than Gordon 2026 (0.0394 thesis units); every positive bound is on the wrong side of Λ ≥ 0.
- `waveAvg a Xi_line` real-rooted for a ≥ 3/8 (was ½).
- PNT+ `classicalZeroFree R` for every R > 8/log 3. The sorried `MT_theorem_1` / `MTY_theorem` need a numerical box 3 ≤ t ≤ 4.22 besides.
- On paper (not formalized): M(x) = O(x^{7/8+ε}).

Formal wiring obstacle: `lean_rh_final` is on Lean 4.28 and the 4.33 `lean_flt_base/rhclose_port` is an uncompiled byte-identical copy. The strip chain's import closure is about 363 modules (≈92k lines, 219 of them vendored SpherePacking for the theta kernel).

## 4v. 2026-10-21 to 25: carried in `BRIDGE_RECORD_2026-10-21_to_25.md`

The notes stop at 4u (2026-10-20). The work of 2026-10-21 to 25 (the Brandt tower in Lean, the strip level and its
dual conductor `q/N₀ = |D|`, the level's own explicit formula by the argument principle, the Pontryagin pencil Π₁ and the
local Weil correspondence, the Krein–Langer realisation, the κ = 1 certificate and the terminal theorem
`riemannHypothesis_of_kappaOne`, the register of negatives) is in `BRIDGE_RECORD_2026-10-21_to_25.md` in this folder,
copied verbatim from `openai-math/LIVE_PROOF.md` §7.9–§7.14 and §8; the Mathlib-only Lean is `new-physics/brandt_bridge/`.
