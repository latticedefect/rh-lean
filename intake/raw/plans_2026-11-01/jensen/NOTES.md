# jensen/: the Jensen-polynomial / Turán route at the 1D level (2026-11-01)

Tom: "it can go to 1d", "okay so launch that then". For `phi_logConcave`: "how do we fix phi log concave, log log
somewhere", "go do it".

`Jensen.lean` (2537 lines, namespace `RH.Jensen`) compiles at the pin with `lake env lean` (about 12 s). It has 0 errors,
and the only warnings are 3 × `declaration uses sorry`, all in the marked skeleton §8.

`LogConcave.lean` (1628 lines, namespace `RH.Jensen.LC`) compiles on its own (about 9 s) with no warnings. Intake files
cannot import each other, so `Jensen.lean` §7½ is a verbatim copy of its body, kept in sync by `certgen/plug.py`.

Neither file contains `axiom`, `native_decide`, `#eval`, `unsafe`, `extern`, `implemented_by` or `partial def`. They
import `Mathlib`, `Vendor.Nov01.Polya`, and the sealed `Theorems` `iteratedDeriv_xiLine_even`, `iteratedDeriv_xiLine_odd`
and `HZero.polya_even`. Intake only: not a module, not sealed, not in the ledger, and nothing is committed.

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

**§7½ `PhiLogConcave`, proved (the body of `LogConcave.lean`, 2026-11-01)**
- **`phi_logConcave : PhiLogConcave`** is `LC.phi_logConcave_of Phi_pos (deriv_Phi_neg_of_ge ·)`. So **`turan`** and the
  new **`jensen_two_hyperbolic : ∀ n, Hyperbolic (jensenPoly 2 n)`** are unconditional.
- Reduction (§E). `q = −Φ′/(tΦ)` has `q′ = −D/(tΦ)²` with `D = tΦΦ″ − tΦ′² − ΦΦ′`, so `D ≤ 0` on `t > 0` suffices.
- Derivatives (§A–§D).
  - The derivatives of Φ are the series `S k = Σ π n² e^{5u/2} p_k(π n² e^{2u}) e^{−π n² e^{2u}}`, with `p₀ = 2y − 3`
    and `p_{k+1} = (5/2)p_k + 2y(p_k′ − p_k)`.
  - They are differentiated termwise on `u > −1/4` (`hasDerivAt_gS`), for `k ≤ 6`.
  - The first terms are split off with an explicit geometric tail bound (`gS_split`).
- **Cut `u₁ = 4/25`.**
- **`t ≥ 4/25`, analytic (`D_nonpos_large`).** This is Tom's log-log picture.
  - `log Φ ≈ −πe^{2t}`, so in `y = πe^{2t}` the `n = 1` term dominates.
  - Write `S_k = K(p_k(y) + ρ_k)`, where the `n ≥ 2` tail satisfies `|ρ_k| ≤ (4000/999)|p_k|(4y)e^{−3y}`.
  - `tanh t ≤ t`, in the form `(y − π)/(y + π) ≤ t`, turns `D ≤ 0` into `G = (y−π)(σ₁² − σ₀σ₂) + (y+π)σ₀σ₁ ≥ 0`.
  - With `e^{−3y} ≤ 1/T₁₂(3y)` (Taylor) and `e^{−3y} ≤ 2.310611·10⁻⁶`, this becomes one polynomial inequality in `y`.
  - After `y = 4.326 + s`, every coefficient is positive (`Rf_nonneg`: `ring_nf; positivity`). Also `πe^{0.32} ≥ 4.326`.
- **`0 < t ≤ 4/25`, certificate (`D_nonpos_small`).**
  - `D = t³(Φβ − α²)`, where `α = Φ′/t` and `β = (tΦ″ − Φ′)/t³`.
  - Φ is even (the sealed `polya_even`, pushed through derivatives by `parity_deriv`). So `Φ′(0) = Φ‴(0) = Φ⁽⁵⁾(0) = 0`.
  - Together with `Φ⁽⁶⁾ ≤ 0` on `[0, 4/25]` this gives, on that interval:
    - `Φ⁽⁵⁾ ≤ 0`;
    - `Φ⁽⁴⁾` decreasing and positive;
    - `Φ‴ ≥ 0` and `Φ″ < 0`;
    - `Φ′ ≤ 0`, so Φ is decreasing.
  - Hence:
    - `α` increases, since `tΦ″ − Φ′ ≥ 0`;
    - `β` decreases, since `t²Φ‴ − 3tΦ″ + 3Φ′ ≤ 0` (via `tΦ⁽⁴⁾ − Φ‴ ≤ 0`);
    - `β ≤ Φ⁽⁴⁾(0)/3`.
  - On each grid cell `[a, b]`, `Φ(a)β(a) ≤ α(b)²` closes `D ≤ 0`.
  - On the first cell `(0, 17/200]` the condition is `Φ(0)Φ⁽⁴⁾(0)/3 ≤ α(17/200)²`, at 60.47 ≤ 62.21. Near 0 this is the
    Taylor-coefficient Turán inequality the earlier notes predicted.
  - Grid: `0, 17/200, 1/10, 3/25, 7/50, 4/25`. The certified ratios `Φ(a)β(a)/α(b)²` are 0.972, 0.908, 0.934, 0.950
    and 0.966.
- **Certificate method.**
  - π comes from `Real.pi_gt_d6`/`Real.pi_lt_d6`, as a rational interval.
  - `exp` of a rational in `[0,1]` comes from its Taylor polynomial (`Real.sum_le_exp_of_nonneg`, `Real.exp_bound′`),
    using `e^y = (e^{y/8})⁸`.
  - At a grid point, the `n = 1, 2` terms of `S k` get a Lipschitz enclosure on a `y`-interval of width about `10⁻⁶`.
    The `n ≥ 3` tail is at most `18|p|(9y)e^{−8y}`.
  - `Φ⁽⁶⁾ ≤ 0` on `[0, 4/25]` uses three `y`-cells in `[3.14, 4.33]`, each with shifted-Horner upper bounds (`plUp`).
  - The numbers are generated by `certgen/emit.py`, with `gen_points.py` and `gen_s6.py`, in exact `fractions` under
    plain `/usr/bin/python3`. `certgen/splice.py` puts them in the file.
  - Every number is re-checked in Lean by `norm_num`. No `decide +kernel` was needed.
- `#print axioms`, from scratch copies: `phi_logConcave`, `turan`, `jensen_two_hyperbolic`, `LC.phi_logConcave_of`,
  `LC.D_nonpos_small`, `LC.D_nonpos_large` and `LC.S6_nonpos` all print `[propext, Classical.choice, Quot.sound]`.

## The exact remaining sorries (all in §8, each a literature statement, none RH-strength except as noted)
1. ~~`phi_logConcave`~~ is **proved** (§7½ above). For the record, the numbers that guided it: q rises from 18.727 at
   t = 0.001, to 19.66 at 0.2 and 41.8 at 1 (`phi_numerics.py`, floating point, not a receipt).
2. `deriv_Phi_neg_of_lt : 0 < u < 1/100 → Φ′(u) < 0` (Pólya). Termwise fails here: the n = 1 term of Φ′ is positive for
   `πe^{2u} < (15+√105)/8 ≈ 3.156`, i.e. u < 0.0023, and at u = 0 the terms cancel exactly (Φ′(0) = 0). So this needs
   `Φ″(0) < 0` plus a second-order estimate, or Pólya's theta-functional-equation argument. Only `deriv_Phi_neg` uses it,
   and the Turán chain does not.
3. `jensen_hyperbolic_of_rh : RH → ∀ d n, Hyperbolic (jensenPoly d n)` (Jensen–Pólya, the converse direction). It needs
   Laguerre–Pólya theory: Hadamard's product for Ξ in `−z²` (genus 0), closure of the LP class under `d/dx`, and Jensen's
   theorem that the Jensen polynomials of an LP function are hyperbolic. None of this is in Mathlib at the pin.
   `rh_iff_jensen_hyperbolic` uses it only for `→`.
4. `gorz : ∀ d, ∃ N, ∀ n ≥ N, Hyperbolic (jensenPoly d n)` (GORZ Theorem 1).

Downstream of a sorry: `deriv_Phi_neg` (from 2) and `rh_iff_jensen_hyperbolic` (from 3) print `sorryAx`. `turan`,
`jensen_two_hyperbolic`, `rh_of_jensen_hyperbolic`, `turan_of_phiLogConcave` and `jensen_two_hyperbolic_of_phiLogConcave`
do **not**.

Sorry 2 now has a short route, which was not taken in this pass. For `0 < t ≤ 17/200`, `Φ′(t)/t ≤ α(17/200) < 0`, from
`LC.alpha_mono`, `LC.S1_a1` and `LC.chain_of`.

## Did the Turán inequalities get proved?
**Yes, unconditionally, in the non-strict form (2026-11-01).**
- `turan n : (2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²` holds for every `n`, and `jensen_two_hyperbolic n` says `J^{2,n}` is
  hyperbolic.
- The chain `phi_logConcave` (§7½) ⟹ `turan_of_phiLogConcave` ⟹ `hyperbolic_two_iff_turan` is kernel-checked. Its
  axioms are `[propext, Classical.choice, Quot.sound]`.
- This is the **non-strict** form. CNV's inequality is strict. Strictness would follow from strict monotonicity of q and
  a positive-measure argument, which is not done here. Non-strict is exactly degree-2 hyperbolicity (discriminant ≥ 0).
- None of this is RH-strength. Degree 2 at every shift is one column of Pólya's criterion, and RH needs every degree
  (`rh_of_jensen_hyperbolic`).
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
  with an explicit, bounded Φ′; Φ′ < 0 on u ≥ 1/100; **`log Φ(√s)` concave and Turán for Φ, unconditional** (§7½).
- What this does and does not move: the route reduces RH to "every `J^{d,0}` is hyperbolic", which is RH-strength
  (proved here as the `←` direction). The proved *partial* results are not RH-strength: degree 2 (now proved here,
  unconditionally); degree 3, Dimitrov–Lucas 2011; all d for n ≥ N(d), GORZ. None of them, nor all of them together,
  closes RH. The gap is uniformity in n at every degree d.
- `phi_logConcave` is proved, so the Turán inequalities for Ξ and degree-2 hyperbolicity at every shift are
  unconditional. If this route continues, the next pieces are:
  - degree 3 (Dimitrov–Lucas), which has the same shape: an explicit kernel inequality plus certificates;
  - all degrees for large shifts (GORZ).

  Neither of them is RH-strength.
