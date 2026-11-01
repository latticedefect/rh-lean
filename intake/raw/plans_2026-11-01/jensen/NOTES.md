# jensen/: the Jensen-polynomial / Turán route at the 1D level (2026-11-01)

Tom: "it can go to 1d", "okay so launch that then".

`Jensen.lean` (927 lines, namespace `RH.Jensen`) compiles at the pin with `lake env lean` (about 5 s): 0 errors, and the
only warnings are 4 × `declaration uses sorry`, all in the marked skeleton §8. It contains no `axiom`, `native_decide`,
`#eval`, `unsafe`, `extern`, `implemented_by` or `partial def`. It imports `Mathlib`, `Vendor.Nov01.Polya`, and the
sealed `Theorems` `iteratedDeriv_xiLine_even`, `iteratedDeriv_xiLine_odd` and `HZero.polya_even`. It is intake only:
not a module, not sealed, not in the ledger, and nothing is committed.

## Sources
* G. Pólya, *Über die algebraisch-funktionentheoretischen Untersuchungen von J. L. W. V. Jensen*, Kgl. Danske Vid. Sel.
  Math.-Fys. Medd. 7 (1927): RH holds iff every Jensen polynomial of Ξ is hyperbolic. Φ > 0, and Φ′ < 0 on u > 0 (Pólya 1926).
* G. Csordas, T. S. Norfolk, R. S. Varga, *The Riemann hypothesis and the Turán inequalities*, Trans. AMS 296 (1986)
  521–541 (CNV): `b̂_m² > ((2m−1)/(2m+1)) b̂_{m−1} b̂_{m+1}`, m ≥ 1. CNV's Φ is `Φ_CNV(t) = Σ(2π²n⁴e^{9t} − 3πn²e^{5t})e^{−πn²e^{4t}}`,
  so ours is `Φ(u) = Φ_CNV(u/2)`. The rescaling multiplies `b_m` by `2^{2m+1}` and leaves both the Turán ratio and the
  log-concavity of `Φ(√s)` unchanged.
* M. Griffin, K. Ono, L. Rolen, D. Zagier, *Jensen polynomials for the Riemann zeta function and other sequences*,
  PNAS 116 (2019) 11103–11110 (GORZ). Their `γ` (`(−1+4z²)Λ(1/2+z)/8 = ξ(1/2+z) = Σ γ(n) z^{2n}/n!`) is exactly this
  file's `γ`, because `xiLine z = ξ(1/2 + iz)` and the sealed `xi_eq_completed` gives ξ = s(s−1)Λ/2.
* Where the Lean proofs come from. The Chebyshev/symmetrisation proof of the general Turán theorem (§5) and the
  locally-uniform Jensen-approximant argument (§4) were written here. Φ > 0 on u ≥ 0 follows the thesis
  `RHClose/RealRootedClosed.lean` `phi_pos_of_nonneg`, rewritten. The summability majorant and the `exp_neg_sq_le` step
  come from the frozen `Phi_bound`.
* Looked at and not used. Thesis `RHClose/{JensenEntire, LaguerrePolya, HankelTower, BudgetRootReality}.lean`:
  JensenEntire is Jensen's *disk* lemma, not Jensen polynomials, and LaguerrePolya is a door with
  `leeYang_gives_realRooted_shape : True`. Inventory cluster "Jensen / Hankel / total positivity" (53 files; most hits
  are Jensen's *inequality*). OpenAI `OAI/Analysis/HyperbolicCones` (Gårding hyperbolic polynomials, a different
  notion). Nothing on Turán inequalities or Jensen polynomials of Ξ exists in either tree or in Mathlib at the pin.

## What is proved (sorry-free; `#print axioms` = `[propext, Classical.choice, Quot.sound]` for every one listed)

**§1 Φ and its moments**
- `Phi_pos_of_nonneg`, **`Phi_pos : ∀ u, 0 < Phi u`**. Each term is positive for u ≥ 0 (`2πn²e^{2u} > 3`), and evenness
  comes from the sealed `polya_even`.
- `b m := ∫_{u>0} u^{2m} Φ(u) du`; `integrableOn_pow_mul_Phi k`; **`b_pos : 0 < b m`**.

**§2 Taylor expansion (target 1, done)**
- `xiLine_differentiable`.
- **`hasSum_xiLine z : HasSum (m ↦ 4(−1)^m b(m) z^{2m}/(2m)!) (Ξ z)`** for every complex z. Built from Mathlib's
  `Complex.hasSum_taylorSeries_of_entire`, the sealed even/odd moment identities, and reindexing by `m ↦ 2m`.
- `γ m := 4 b(m) m!/(2m)!`, `γ_pos`, **`hasSum_xiLine_γ : Ξ(z) = Σ γ(m)(−z²)^m/m!`**.

**§3 Jensen polynomials; degree 2 = Turán (part of target 4)**
- `jensenPoly d n : ℝ[X] = Σ_{j≤d} C(d,j) γ(n+j) X^j`, `Hyperbolic p := ∀ z : ℂ, aeval z p = 0 → z.im = 0`, `aeval_jensenPoly`.
- `quadratic_realRoots_iff`: if a > 0, then `c + 2βz + az²` has only real zeros iff `ac ≤ β²`.
- `γ_turan_iff_b`: `γ(n+2)γ(n) ≤ γ(n+1)² ↔ (2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²` (exact factorial algebra).
- **`hyperbolic_two_iff_turan n : Hyperbolic (jensenPoly 2 n) ↔ (2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²`**. With m = n+1 this is
  CNV's `b_m² ≥ ((2m−1)/(2m+1)) b_{m−1} b_{m+1}`.

**§4 Pólya's direction of the Jensen criterion (target 4, the direction that matters for an attack)**
- `jw d j = C(d,j)/d^j`, with `jw_le : jw d j ≤ 1/j!` (Mathlib `Nat.choose_le_pow_div`) and `tendsto_jw : jw d j → 1/j!`
  (Mathlib `ProbabilityTheory.tendsto_choose_mul_pow_atTop`, the Poisson-limit lemma).
- `jensenApprox d z = Σ_{j≤d} jw d j γ(j)(−z²)^j = J^{d,0}(−z²/d)` (`jensenApprox_eq_aeval`).
- `summable_γ_pow R`: `Σ γ(j)R^{2j}/j!` converges, because it is `Ξ(iR)`.
- `norm_xiLine_sub_jensenApprox_le` gives the uniform bound `‖Ξ z − J^{d,0}(−z²/d)‖ ≤ Σ_j (1/j! − jw d j) γ(j) R^{2j}` on
  `‖z‖ ≤ R`. `tendsto_jensenErr` shows this bound → 0, by Tannery (`tendsto_tsum_of_dominated_convergence`).
- **`tendstoLocallyUniformly_jensenApprox`**: `J^{d,0}(−z²/d) → Ξ(z)` locally uniformly.
- `jensenApprox_realRooted`: if `J^{d,0}` is hyperbolic then all its zeros are negative (its coefficients are positive),
  so every zero of `z ↦ J^{d,0}(−z²/d)` is real.
- **`rh_of_jensen_hyperbolic : (∀ d ≥ 1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis`** (Mathlib's RH). The proof goes
  through the vendored real-zero door `rh_of_realRooted_approximants` (Hurwitz). Only shift 0 is needed.

**§5 A general Turán theorem (target 3's "general lemma: Φ with properties P ⟹ Turán")**
- `mom f k = ∫_{t>0} t^{2k} f`. `integral_pow_mul_deriv` is integration by parts:
  `∫ t^{2k+1} f′ = −(2k+1) mom f k`.
- **`turan_of_monotone`**: assume f > 0 on (0,∞), f differentiable there, all moments of f and of f′ integrable,
  `t^{k+1}f → 0` at 0⁺, `t^k f → 0` at ∞, and `q(t) = −f′(t)/(t f(t))` monotone on (0,∞) (equivalently, `log f(√s)` is
  concave). Then `(2n+1) mom f n · mom f (n+2) ≤ (2n+3) mom f (n+1)²` for all n.
  Proof: write `(2k+1)·mom k = ∫ t^{2k+1}(−f′)` and expand the difference as a product integral (`integral_prod_mul`).
  Symmetrising gives the integrand `f(s)f(x)(sx)^{2n+2}(x+s)·(x−s)(q(x)−q(s)) ≥ 0` on `(0,∞)²`.

**§6 Φ′ (target 2, partly)**
- `phiTermD` is the termwise derivative and `hasDerivAt_phiTerm` proves it. `abs_phiTermD_le` bounds it by
  `K e^π n⁶e^{−πn}·e^{13u/2−πe^{2u}}` on u ≥ 0, using `lin_le_pi_exp : 13u/2 ≤ πe^{2u}`.
- **`hasDerivAt_Phi : u > 0 → HasDerivAt Phi (Σ' n, phiTermD u n) u`** (`hasDerivAt_tsum_of_isPreconnected` on (0,∞)).
  `deriv_Phi_eq`; `abs_deriv_Phi_le : |Φ′(u)| ≤ C e^{13u/2−πe^{2u}}`.
- `phiTermD_eq` writes the term as `πn²e^{5u/2}(15y − 15/2 − 4y²)e^{−y}` with `y = πn²e^{2u}`. **`deriv_Phi_neg_of_ge :
  1/100 ≤ u → Φ′(u) < 0`** holds because every term is negative there (`y ≥ 3.2`).

**§7 Turán for Φ from one property of Φ (target 3)**
- `PhiLogConcave := MonotoneOn (t ↦ −Φ′(t)/(tΦ(t))) (0,∞)`, i.e. `log Φ(√s)` is concave.
- `abs_Phi_le`, `integrableOn_pow_mul_deriv_Phi`, `tendsto_pow_mul_Phi_zero`, `tendsto_pow_mul_Phi_atTop` discharge every
  other hypothesis of §5.
- **`turan_of_phiLogConcave : PhiLogConcave → ∀ n, (2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²`** and
  **`jensen_two_hyperbolic_of_phiLogConcave : PhiLogConcave → ∀ n, Hyperbolic (jensenPoly 2 n)`**.

## The exact remaining sorries (all in §8, each a literature statement, none RH-strength except as noted)
1. `phi_logConcave : PhiLogConcave`. This is the CNV key analytic input; my recollection is that CNV's proof rests on
   the log-concavity of Φ(√t), so check the exact formulation against the paper before citing it. It is a property of
   the explicit kernel and is **not** RH-strength. Numerically q rises monotonically: 18.727 at t = 0.001, 18.79 at
   0.05, 19.66 at 0.2, 24.3 at 0.5, 41.8 at 1 (`phi_numerics.py`, floating point, not a receipt).
   Why it is not done: it needs `Φ″` termwise, plus a uniform inequality `tΦΦ″ − tΦ′² − ΦΦ′ ≤ 0` on all of (0,∞). Near
   t = 0 that expression is `(Φ₀Φ₄/3 − Φ₂²) t³ + O(t⁵)`, with Φ_k the Taylor coefficients at 0. So the small-t case is
   itself a Turán-type inequality for Φ's own Taylor coefficients, and it needs rigorous evaluation of three theta-type
   sums at u = 0 to a few digits (numerically the coefficient is ≈ −9.4). For large t the n = 1 term dominates and a
   tail bound should work. Both pieces are formalizable in principle, but they are a separate numeric-analysis project.
2. `deriv_Phi_neg_of_lt : 0 < u < 1/100 → Φ′(u) < 0` (Pólya). Termwise fails here: the n = 1 term of Φ′ is positive for
   `πe^{2u} < (15+√105)/8 ≈ 3.156`, i.e. u < 0.0023, and at u = 0 the terms cancel exactly (Φ′(0) = 0). So this needs
   `Φ″(0) < 0` plus a second-order estimate, or Pólya's theta-functional-equation argument. Only `deriv_Phi_neg` uses it,
   and the Turán chain does not.
3. `jensen_hyperbolic_of_rh : RH → ∀ d n, Hyperbolic (jensenPoly d n)` (Jensen–Pólya, the converse direction). It needs
   Laguerre–Pólya theory: Hadamard's product for Ξ in `−z²` (genus 0), closure of the LP class under `d/dx`, and Jensen's
   theorem that the Jensen polynomials of an LP function are hyperbolic. None of this is in Mathlib at the pin.
   `rh_iff_jensen_hyperbolic` uses it only for `→`.
4. `gorz : ∀ d, ∃ N, ∀ n ≥ N, Hyperbolic (jensenPoly d n)` (GORZ Theorem 1).

Downstream of a sorry: `turan` (from 1), `deriv_Phi_neg` (from 2) and `rh_iff_jensen_hyperbolic` (from 3) all print
`sorryAx`. `rh_of_jensen_hyperbolic`, `turan_of_phiLogConcave` and `jensen_two_hyperbolic_of_phiLogConcave` do **not**.

## Did the Turán inequalities get proved?
**Conditionally, yes; unconditionally, no.** The whole chain is kernel-checked:
`PhiLogConcave ⟹ (2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)² ∀ n ⟺ J^{2,n} hyperbolic ∀ n`. What remains is one explicit
property of the explicit function Φ (sorry 1).
- This is the **non-strict** form. CNV's inequality is strict. Strictness would follow from strict monotonicity of q and
  a positive-measure argument, which is not done here. Non-strict is exactly degree-2 hyperbolicity (discriminant ≥ 0).
- The m = 1 case by explicit integral bounds was assessed and not attempted. The slack is small: `b₁²/(b₀b₂) ≈ 0.3583`
  against `1/3`, about 7.5% (`phi_numerics.py`). Bounding it rigorously needs certified quadrature of the theta series,
  which costs more than the general route.

## Target 5 (GORZ): assessment
Their proof has four steps. (i) An asymptotic expansion of `γ(n)` as n → ∞, from a saddle-point (Laplace) analysis of
the Φ-moments `b(n) = ∫ u^{2n}Φ`, where Φ's leading term `e^{9u/2 − πe^{2u}}` gives the saddle. (ii) The resulting
expansion `log(γ(n+j)/γ(n)) = A(n)j − δ(n)²j² + O(δ³)` with `δ(n) → 0`. (iii) The renormalised
`Ĵ^{d,n}(X) = δ^{−d}γ(n)^{−1} J^{d,n}((δX − 1)/exp A)` converges to the Hermite polynomial `H_d(X)`. (iv) `H_d` has d
distinct real roots, and hyperbolicity is stable under small perturbation (Hurwitz, in the polynomial case).

Reachable here: (iv) and the algebra of (iii) given (ii). Mathlib has `Polynomial.hermite` but, as far as a grep shows,
no theorem that its roots are real and simple. Not reachable in this pass: (i)/(ii), a quantitative Laplace method with
uniform error terms for these specific moments. So `gorz` stays a precise skeleton. As far as I know, Pólya's criterion
needs all (d, n) and GORZ gives each d only for n ≥ N(d), so GORZ is not RH-strength and does not close RH.

## Verdict
- New and real, all sorry-free, at the pin: Φ > 0; b(m) > 0; the Taylor expansion of Ξ in the moments; the
  normalisation γ; degree-2 Jensen hyperbolicity ⟺ CNV Turán (exact); **Pólya's direction `(∀ d, J^{d,0} hyperbolic) → RH`**,
  end to end into Mathlib's `RiemannHypothesis`; a general Turán theorem from log-concavity of `f(√s)`; Φ differentiable
  with an explicit, bounded Φ′; Φ′ < 0 on u ≥ 1/100; Turán for Φ conditional on one explicit kernel property.
- What this does and does not move: the route reduces RH to "every `J^{d,0}` is hyperbolic", which is RH-strength
  (proved here as the `←` direction). The proved *partial* results in the literature (degree 2 here modulo one kernel
  lemma; degree 3, Dimitrov–Lucas 2011; all d for n ≥ N(d), GORZ) are not RH-strength. None of them, nor all of them
  together, closes RH. The gap is uniformity in n at every degree d.
- Best next step if this route continues: prove `phi_logConcave` (sorry 1). It is a finite, explicit, non-RH analytic
  statement whose t³ coefficient near 0 is a numeric inequality between three convergent theta-type sums. Proving it
  would make the Turán inequalities for Ξ, and degree-2 hyperbolicity at every shift, unconditional.
