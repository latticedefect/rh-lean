# golden_low_levels — proposal (registered 2026-11-16, before any computation)

Tom: "Yes, build it" (the level chain of the golden field), then "Levels 2 to 4". The run measures, on the stored level
grid, the lowest value of the archimedean form on even windows of zero pole moment at levels 2 to 4, against the
threshold `−½ log 5` below which the golden form `weilFormG` is negative. It proves nothing.

## The door (read in Lean)
Intake `RH.Bootstrap.GoldenChain` (`intake/raw/plans_2026-11-16/modular_bootstrap/GoldenChain.lean`, 15 theorems,
standard axioms; its definitions of the golden form are its own, not sealed):
* `riemannHypothesis_of_pfLevelG_ge_three`: `WeilCriterionG` (not proved) and `PFLevelG n` for every integer `n ≥ 3` give
  Mathlib's `RiemannHypothesis`.
* `pfLevelG_of_le_two`: `PFLevelG x` for `1 < x ≤ 2`.
* `weilFormG_lt_four_plancherel`: for `x < 4`, on a level-`x` window `g` of zero pole moment,
  `weilFormG x g = (2/π) ∫₀^∞ ĝ(τ)² k(τ) dτ + log 5 · ∫ g²`, `k = archKernel`. No prime enters (2 and 3 are inert).
* `pfLevelG_lt_four_iff`: for `x < 4`, `PFLevelG x` iff `(2/π) ∫ ĝ² k ≥ −log 5 · ∫ g²` on every such window.

So for `x < 4`, with `A(g) = (1/π) ∫₀^∞ ĝ² k dτ` (the archimedean form), `PFLevelG x` is `A(g) ≥ −½ log 5 · ‖g‖²` on
windows of zero pole moment.

## Objects (fixed before the run)
* Levels: the 160 stored rung-1 levels `x = 2.0000, 2.0125, …, 3.9875` of `2026-11-12_door_ground_states` (its grid
  `x = 1.5 + 0.0125 k`); `a = ½ log x`. The level `x = 4` is computed and reported with no verdict (the Lean identity is
  for `x < 4`; at `x = 4` the norm-4 term meets the edge of the window, which is not a Lean statement here).
* Basis: the even Legendre functions `P_{2i}(w/a)`, `i < J`, on `[−a, a]`, `J = 64` (the stored basis size).
* `Ar`: the matrix of the archimedean form `A` in that basis; `G`: the Gram matrix; `c`: the pole vector
  `c_i = ∫ P_{2i}(w/a) cosh(w/2) dw`. All three as `door_ground_states` computes them (`dps = 70`, `N = 360`); the
  generator takes that code after it has been read end to end (it has not been read in this pass).
* `μ(x)`: the lowest generalised eigenvalue of `Ar` with respect to `G` on the subspace `cᵀ v = 0` (zero pole moment).
* The golden margin: `m(x) = 2 μ(x) + log 5`. `PFLevelG x` in this basis is `m(x) ≥ 0`.

## Disclosure
Seen before this registration:
* `2026-11-01_widen_budget`: `λ(2) = 0.5470`, `λ(3) = 9.451e−4` (the lowest value of `ζ`'s form on windows of zero pole
  moment at levels 2 and 3; at level 2 that form has no prime, so it is `μ(2)`); its budget line on the level-3 ground
  state, `0.3991 − 0.2498 + 0 − 0.1484`, whose first two terms are the archimedean form on that one vector.
* `2026-11-01_parity_gap`: its table of `A₀` (the form without the pole term, primes included), `x = 1.05 … 10`.
* `2026-11-12_door_ground_states`: the table of `μ₁`, `μ₂` of the door's form with its primes; no prime-free value.
* By hand in this session (an estimate, not a computation): the lowest window of zero pole moment has its transform
  near frequency `π/a`, so `μ(x)` is near `k(π/a)`: positive at level 2, and somewhere between `−0.3` and `−0.8` at
  level 4, against the threshold `−½ log 5 ≈ −0.805`. The margin at level 4 is not obviously positive.
Not seen: `μ(x)` at any level above 2; `Ar` alone at any level; no run of this question exists in `compute/INDEX.md`
(searched by "golden", "arch", "pole-free", "prime-free", "level").

## HYPOTHESIS
* **HG** (the golden form is positive up to level 4): `m(x) > 0` at every one of the 160 levels.

## WHAT WOULD REFUTE IT
* RG: `m(x) ≤ 0` at some level `x < 4` where control C3 holds (the value is converged in the basis size).

## Verdict rule (any failed control makes the verdict inconclusive)
Positive if HG holds; negative if RG holds; inconclusive otherwise.
Reported with no verdict: `μ(x)` and `m(x)` at every level and at `x = 4`; the level, if any, where `μ` first falls below
`0`; the smallest `m` and its level; the two lowest eigenvalues on the subspace (the gap).

## Controls
* C1 (same object as the earlier run): `μ(2) = 0.5470` to `10⁻³`.
* C2 (nesting): `μ(x)` is non-increasing in `x` up to `10⁻⁸` (a window of zero pole moment at a level is one at every
  higher level).
* C3 (basis size): at `x ∈ {2.5, 3, 3.5, 3.9875}`, `J = 48` and `J = 64` give `μ` within relative `10⁻³` (absolute
  `10⁻⁶` where `|μ| < 10⁻³`).
* C4 (an upper bound from stored data): `μ(3) ≤ 0.3991 − 0.2498 + 10⁻³`.
* C5 (precision): four levels recomputed at `dps = 100` agree to `10⁻³⁰`.

## What the run does not show
* `μ(x)` is a minimum over a finite basis: it is an upper bound for the true infimum. A negative `m` at a converged
  level exhibits a window with negative golden form; a positive `m` is not a proof of `PFLevelG x`.
* `WeilCriterionG` is not proved, and the golden form's definitions are not checked against a proof of it; a positive
  verdict says only that the chain is not dead below level 4.
* Nothing about levels `≥ 4`, where the terms at 4, 5, 9, 11 enter.

## Amendment 1 (2026-11-16, before any computation): the disclosure, completed
The search of `compute/INDEX.md` named in the disclosure returned earlier runs that share the idea or the name; the
sentence "no run of this question exists" stands only in the sense that none computes `μ(x)` above level 2 or the form
of `ζ · L(·, χ₅)`. By receipt (index rows read; the receipts themselves were not opened in this pass):
* `2026-10-30_rung_x2` (positive): the band theorem's margin on the prime-free rung `x < 2`. The same object as here
  (the archimedean form where no prime enters) below level 2.
* `2026-10-26_kappa_resonance` (negative): the generalised eigenvalues of the pole-free window form `arch − comb` as the
  window length grows, for `ζ`, `L(η)` and a control. With the comb; not prime-free.
* `2026-10-29_golden_cone` (verdict A), `2026-10-29_phi_spiral` (mixed), `2026-10-31_golden_cx` (negative): "golden" by
  name: the Weil element in `ℝ ⊗ ℚ(√5)` at Brandt levels, the Hecke action on golden pairs, the golden stretch
  `W_{x^φ}(h(·/φ)) ≥ c_x W_x(h)`. None is the level form of `ζ · L(·, χ₅)`.
No object, hypothesis, control or verdict rule is changed by this amendment.

## Amendment 2 (2026-11-16, before any computation): control C2's tolerance, and what the generator reuses
* C2 as registered asks `μ(x)` non-increasing "up to `10⁻⁸`". The reason given (a window of zero pole moment at a level
  is one at every higher level) holds for the true infimum; the computed `μ` is a minimum over polynomials of bounded
  degree on `[−a, a]`, and a polynomial cut off at a smaller `a` is not such a polynomial on the larger interval, so the
  computed values are not nested exactly. C2 becomes: `μ(x_{k+1}) ≤ μ(x_k) + 10⁻⁶` for consecutive levels.
* One more control, internal: at every level the minimiser returned has pole moment, `‖·‖² − 1` and Rayleigh quotient
  minus `μ` all below `10⁻³⁰` in absolute value.
* The generator (`compute/sage/golden_low_levels/golden_low_levels.py`) imports `widen_budget` only (`_load`, `gl_nodes`,
  `legendre_vals`, `cmin`) and copies the archimedean part of `breathing_ladder.level_real`; `widen_budget.py`,
  `breathing_ladder.py` and `door_ground_states.py` were read end to end before it was written. The even cache is
  `.lake/breathing/cache64.json` (sha256 `0dce3173…ba50f6`, not in git), the one `door_ground_states` used.
* A smoke test (`J = 8`, the one level `x = 2.0000`, where the value is already known) is run first and not kept.
No object, hypothesis, verdict rule or other control is changed.

Nothing computed; the generator is committed with this amendment, before its run.
