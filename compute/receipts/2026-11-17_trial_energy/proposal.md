# trial_energy — proposal (registered 2026-11-17, before any computation)

Tom: "well how can we establish hconv", "is there a truncation sprectral cutoff or somethign here", then, to "Register a
run that measures the trial energy η directly, without the truncated basis?": "okay register it then wrap up please".
The run measures the one number the gap-and-trial door needs and the record has never measured: the energy excess `η`
of Connes's trial function over the bottom of the door's form, with the form evaluated on the function itself and not
on its projection to a Legendre basis. It proves nothing, and it does not establish `hconv` or the door's condition.

## The door (read in Lean)
Intake `RH.Letter.riemannHypothesis_of_gap_and_trial` (`intake/raw/plans_2026-11-16/thesis_holonomy/LetterConvergence.lean`):
at levels `k`, a symmetric form with a simple lowest value `ε k`, unit eigenvector `θ k` and gap `δ k > 0` on its
orthogonal complement; a trial vector `v k` whose transform is the letter's approximant, with energy at most
`(ε k + η k)‖v k‖²`; a transform bounded on the half strip by `Mbar k` times the norm. If the approximants converge to
`Ξ` on closed substrips (Fact 6.4, stated, not proved) and `Mbar k · √(η k / δ k) · ‖v k‖ → 0`, RH holds. In that door
`hconv` is replaced by the gap, the trial energy and Fact 6.4. `2026-11-16_letter_trial_distance` measured the distance
`d`, which the door's `trial_close` bounds by `√(η/δ)`; it did not measure `η`.

## Objects (fixed before the run)
* Levels: every fifth rung-1 (`ζ`) level of `compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl` (in git;
  sha256 `27ab31ff09c767e943df8524cdf93aecac710368b9bb93b522e514af37aa065c`), `x = 1.5 + 0.0625 k`, `k = 0 … 40`
  (41 levels; 33 with `2 ≤ x ≤ 4`). `a = ½ log x`, `λ = √x`.
* Stored values: `μ₁⁽⁶⁴⁾(x)`, the lowest of the merged spectrum of both sectors (the even sector's first value, the
  ground state being even at every level), and `μ₂⁽⁶⁴⁾(x)`, the second (the odd sector's first), from `ladder.jsonl`
  (basis size 64, 70 digits); `δ = μ₂⁽⁶⁴⁾ − μ₁⁽⁶⁴⁾`. At `x ∈ {2, 3, 4}` also `μ₁⁽⁸⁰⁾`, `μ₂⁽⁸⁰⁾` from `conv.jsonl` (sha256
  `93edfc8acc1e7d6f1d3e95a7e8400f5079b006dc00ec5f97121520fb14b2ecd9`). Nothing about the form's spectrum is recomputed.
* The door's form on a real function `g` on `[−a, a]` (zero outside), read from `door_ground_states.level_par` and
  `form_M` (rung 1) and its header's pole term:
  `W_x(g) = C₀ F(0) + 2 ∫₀^{2a} [F(0) e^{−2v} − e^{−v/2} F(v)] / (1 − e^{−2v}) dv − 2 Σ_{m < x} Λ(m) m^{−1/2} F(log m)
  + 2 A₊ A₋`, with `F(v) = ∫ g(w) g(w + v) dw`, `C₀ = −(γ + log π + log(1 − e^{−4a}))`, `A± = ∫ g(w) e^{±w/2} dw`, the sum
  over prime powers `m < x`. Control C1 checks that this formula reproduces the stored values.
* Trial function `K_x`: `2026-11-16_letter_trial_distance`'s, built by its `Trial` class unchanged (`h_λ` the
  vanishing-integral combination of the first and third even prolate functions of `[−λ, λ]`, Legendre size 120;
  `K_x(w) = e^{w/2} Σ_{n ≤ e^{a−w}} h_λ(n e^w)`), with its jumps at `w = a − log n` kept.
* Evaluation without a basis: `F(v)` by Gauss–Legendre on the pieces of `w` between the breakpoints of `K_x(w)` and
  `K_x(w + v)`; the `v`-integral on the pieces of `[0, 2a]` between the differences of `K_x`'s breakpoints; 120 nodes per
  piece in both; `‖K_x‖²` and `A±` on `K_x`'s own pieces with 120 nodes; 60 digits. The node counts may be changed once,
  before any computation, in a dated amendment committed with the generator.
* `R(x) = W_x(K_x) / ‖K_x‖²`, the trial function's energy.
* `η_J(x) = R(x) − μ₁⁽ᴶ⁾(x)`, `J = 64` at every level, `J = 80` at `x ∈ {2, 3, 4}`.
* `D_η(x) = √(η₆₄(x) / δ(x)) · √(√x · log x)`: the door's `Mbar · √(η/δ)` (`‖v‖ = 1`).
* `ρ(x) = η₆₄(x) / (δ(x) d(x)²)`, `d` from `letter_trial_distance/data/levels.jsonl`: how far the bound `δ d² ≤ η` of
  `gap_closeness` is from equality.
* Resolution at a level with both basis sizes: `|μ₁⁽⁶⁴⁾ − μ₁⁽⁸⁰⁾| ≤ η₈₀ / 4`.
* Slopes: least-squares slope of the logarithm against `log x` over the levels with `2 ≤ x ≤ 4`.

## Disclosure
Seen before this registration:
* `2026-11-16_letter_trial_distance` (positive on both parts): `d` falls from `0.120` at `x = 1.5` to `7.8·10⁻⁴` at
  `x = 4`, slope of `log d` `−4.58`, of `log D` `−3.85`; `η_min = δ d²` is `7.1·10⁻⁹`, `1.7·10⁻¹¹`, `9.9·10⁻¹⁴`,
  `2.9·10⁻¹⁶` at `x = 2.5, 3, 3.5, 4`, and `μ₁`, `μ₂` are `7.6·10⁻¹³` and `4.8·10⁻¹⁰` at `x = 4`. If `η` were of the size of
  `μ₁`, `√(η/δ)` would be about `0.04` at `x = 4` and the door's quantity would not fall; if `η` were near `η_min`, `D_η`
  would follow `D`.
* `2026-11-12_door_ground_states`, read today for this registration: at `x = 4`, `μ₁⁽⁶⁴⁾ = 7.5660·10⁻¹³` and
  `μ₁⁽⁸⁰⁾ = 7.5477·10⁻¹³` (difference `1.8·10⁻¹⁵`, larger than `η_min(4)`); odd lowest `4.7688·10⁻¹⁰` and
  `4.7626·10⁻¹⁰`. The stored vectors are in double precision. The `J`-differences at `x = 2, 3` were not looked at.
* `2026-11-16_letter_envelope_reach`, `2026-11-17_centred_envelope` (transforms, not energies), `2026-11-01_widen_budget`
  (bottoms falling faster than exponentially), `2026-11-12_prolate_harmonics`, `2026-11-12_sturm_commutator`,
  `2026-10-30_cand_connes`: none computes the form on the trial function.
* `intake/raw/plans_2026-11-16/thesis_holonomy/NOTES.md` §3.5–3.6 (the door, `η` "not computed", the reason given there:
  the cancellation a truncated basis does not keep).
* The LMFDB (`door_repairs/NOTES.md`, quick test): not used; the run needs no L-function data beyond `Λ(m)`.
Not seen: any value of `W_x(K_x)`, `R` or `η`.

## HYPOTHESIS
* **Hη** (the door's condition, numerically): `η₆₄ > 0` at every level, and the slope of `log D_η` over `[2, 4]` is
  negative with `D_η(4) ≤ D_η(2) / 2`.

## WHAT WOULD REFUTE IT
* **Rη**: the slope of `log D_η` over `[2, 4]` is nonnegative, or `D_η(4) ≥ D_η(2)`.

## Verdict rule (any failed control makes the verdict inconclusive)
* Resolved: the resolution condition holds at `x = 2, 3, 4`. Not resolved: the verdict is inconclusive, and the run
  reports that the basis truncation of the stored bottom is coarser than the trial energy.
* Positive if resolved and Hη holds; negative if resolved and Rη holds; inconclusive otherwise.
* Reported with no verdict: `R`, `η₆₄`, `η₈₀`, `δ`, `D_η`, `ρ`, `η₆₄/μ₁` at every level; the slopes of `log η₆₄`,
  `log(η₆₄/δ)`, `log D_η`; whether `R < μ₁⁽⁸⁰⁾` anywhere (the trial function below the truncated bottom, so the true
  bottom is lower than the stored one by at least the difference); the four parts of `W_x(K_x)` (archimedean, primes,
  pole, `C₀ F(0)`) at `x = 2, 3, 4`.

## Controls
* C1 (the formula): the evaluator applied to the stored even ground state and to the stored odd lowest vector (as
  polynomials in `w/a`) gives `μ₁⁽⁶⁴⁾` and the odd sector's first value to `10⁻²⁰` absolute at `x ∈ {2, 3, 4}`, and the
  `J = 80` vectors give the `J = 80` values to the same tolerance.
* C2 (quadrature): `R` at `x ∈ {2, 3, 4}` with 180 nodes per piece agrees with 120 to `10⁻²⁵` absolute.
* C3 (precision): `R(4)` at 80 digits agrees with 60 to `10⁻²⁵` absolute.
* C4 (the trial function): `‖K_x‖²` and `⟨K_x, θ_x⟩` agree with `letter_trial_distance`'s stored `normK2`, `ip` to
  relative `10⁻²⁰` at every level of this run.
* C5 (the prime side): `F(log m)` for every `m < x` at `x ∈ {3, 4}` by the pieces of `w` and by 400 nodes on each piece
  agree to `10⁻³⁰`.

## What the run does not show
* It does not establish `hconv` or the door's condition: the levels stop at `x = 4` (the stored ground states), and
  a fall on 33 levels is a trend, not a limit.
* `μ₁⁽ᴶ⁾` is the bottom of a truncated basis, an upper bound for the bottom of the form; so `η_J` is a lower bound for
  the trial function's true excess, and a small `η_J` does not by itself show a small true `η`. The resolution clause
  asks the basis error to be small against `η`, at three levels only.
* Fact 6.4 and the realisation (items 1 and 4 of the thesis_holonomy notes' list) are not touched.

## NODES
None in the DAG. Context: intake `RH.Letter.riemannHypothesis_of_gap_and_trial`, `RH.Letter.trial_close`.
