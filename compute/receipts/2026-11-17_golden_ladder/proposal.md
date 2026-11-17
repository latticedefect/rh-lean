# golden_ladder — proposal (registered 2026-11-17, before any computation)

Tom: "should we add more levels", then "okay go" (to "Register the proposal for the golden levels past 4?"), and during
the registration: "for primes under 3 I think if we do a couple it's a good guide and will be save" (read here as: a few
entering prime terms are enough of a guide; the range below brings in the terms at 4, 5, 9 and 11 and no more). The run
measures, in a finite basis, the lowest value of the golden form on even windows of zero pole moment at levels 4 to 12.
It proves nothing.

## The door (read in Lean)
Intake `RH.Bootstrap.GoldenChain` (`intake/raw/plans_2026-11-16/modular_bootstrap/GoldenChain.lean`, 41 theorems and
lemmas, standard axioms; not sealed, its definitions of the golden form are its own):
* `riemannHypothesis_of_pfLevelG_ge_three_levels`: `PFLevelG n` for every integer `n ≥ 3` gives Mathlib's
  `RiemannHypothesis` (with `weilCriterionG`, proved there). The levels are the door's only input.
* `PFLevelG x`: `0 ≤ weilFormG x g` on every level-`x` window `g` of zero pole moment; `weilFormG = weilForm + weilFormChi5`.
* `weilFormG_eq_of_poleFree`: on such a window,
  `weilFormG x g = 2 weilForm x g + 2 (primeComb x g − primeCombChi5 x g) + log 5 · ∫ g²`.
  With `A(g) = (1/π) ∫₀^∞ ĝ² · archKernel` and `weilForm x g = A(g) − 2 primeComb x g` on such a window, that is
  `weilFormG x g = 2 A(g) + log 5 · ∫ g² − 2 Σ_{n ≤ x} Λ(n) (1 + χ₅(n)) / √n · autocorr g (log n)`.
* `chi5v_small`: `χ₅ = 1, −1, −1, 1, 0, −1, 1, 1` at `1, 2, 3, 4, 5, 7, 9, 11`. So the terms at 2, 3, 7, 8 vanish, the
  terms at 4, 9, 11 enter with weight 2 and the term at 5 with weight 1; below level 13 nothing else enters.
* Proved levels: `pfLevelG_of_le_two` (`1 < x ≤ 2`). Measured: `2026-11-16_golden_low_levels` (`2 ≤ x < 4`, positive).

## Objects (fixed before the run)
* Levels: `x = 4.0000, 4.0500, …, 12.0000` (161 levels); `a = ½ log x`.
* Basis: the even Legendre functions `P_{2i}(w/a)`, `i < J`, on `[−a, a]`; `J = 64`, `dps = 70`, `N = 360`, cache
  `.lake/breathing/cache64.json` (sha256 `0dce3173…ba50f6`, not in git; the cache of `2026-11-16_golden_low_levels`).
* `Ar`, `G`, `c`, `Pr_m`: the matrices of the archimedean form, the Gram form, the pole vector, and for each prime
  power `m < x` the matrix of `−2 Λ(m)/√m · autocorr(log m)`, exactly as `breathing_ladder.level_real` computes them
  (the function is copied unchanged into the generator; `breathing_ladder` is not imported, since it imports
  `dedekind_gaussian`, which has not been read).
* The golden matrix: `F_G = 2 Ar + log 5 · G + Σ_{m < x} (1 + χ₅(m)) Pr_m`, `χ₅(m)` by `m mod 5` (`0 ↦ 0`, `1, 4 ↦ 1`,
  `2, 3 ↦ −1`).
* `μ_G(x)`: the lowest generalised eigenvalue of `F_G` with respect to `G` on the subspace `cᵀ v = 0`
  (`widen_budget.cmin`). `PFLevelG x` in this basis is `μ_G(x) ≥ 0`. At `x = 4.0000` no term has entered and
  `μ_G(4) = m(4)` of `golden_low_levels`.
* Basis-size check: the levels `5, 6, 7, 8, 9, 10, 11, 12` recomputed with `J = 80` (cache `.lake/breathing/cache80.json`,
  sha256 `d99f1a17…f6e891`, not in git). `x_res` is the largest of those levels such that at it and at every smaller one
  of them the `J = 64` and `J = 80` values of `μ_G` agree to relative `5·10⁻²`. Levels above `x_res` get no verdict.

## Disclosure
Seen before this registration:
* `2026-11-16_golden_low_levels` (opened; its run is this session's): `μ`, `m` at 161 levels `2 ≤ x ≤ 4`;
  `m(3.9875) = 1.3054`, `m(4.0000) = 1.300774753819905050934160596637637504362`.
* `2026-11-12_breathing_ladder` (its `RUN.md` head and `data/conv.jsonl` opened in this pass, to find a control for the
  prime terms): the pole-free ground values at `J = 64`, `dps = 60`, `N = 300`: `ζ`: `0.54703487` at 2,
  `9.4525002241992·10⁻⁴` at 3, `9.87048288900096·10⁻⁸` at 4; `ℚ(i)`: `1.7105` at 2.5, `1.1820` at 5, `0.02160` at 8,
  `1.727·10⁻⁴` at 12. Its script's control dictionary (read while reading the script): `ℚ(i)` `λ₁ = 1.5075, 1.4407,
  1.1820, 0.36647` at `x = 3, 4, 5, 6`.
* `2026-11-01_widen_budget` (`λ(2) = 0.5470`, `λ(3) = 9.451·10⁻⁴`), `2026-11-01_parity_gap` (its table of `A₀`),
  `2026-11-12_door_ground_states` (rung-1 table, proposal, results): opened earlier in this session.
* By hand (an estimate, not a computation): the golden form starts at 1.30 at level 4 and loses the terms at 4 (weight
  `2 log 2 / 2`) and 5 (weight `log 5 / √5`) by level 6; `ℚ(i)` falls from 1.44 to 0.37 between 4 and 6 and to `2·10⁻⁴`
  by 12. Guess: `μ_G` of order `0.1` at level 6 and of order `10⁻³` or smaller by level 12. If the Riemann hypothesis
  holds for `ζ` and for `L(·, χ₅)` then `μ_G ≥ 0` at every level (the true infimum is `≥ 0` and a finite-basis minimum
  is above it), so a positive result is the expected one; the run's information is the size of the margin, and that the
  form as defined and as computed is not negative.
Earlier runs of the same computation for other fields or of the same name, by receipt (index rows read; receipts not
opened unless listed above): `2026-11-08_dedekind_gaussian_ladder` (`ℚ(i)`, `x = 3 … 12`), `2026-11-08_dedekind_transfer`
(negative), `2026-11-12_breathing_ladder_2` (`ℚ(i)` to `x = 20`, `J = 64`), `2026-11-12_rung_minus3` (`ℚ(√−3)`,
`x = 2 … 20`), `2026-11-12_sturm_commutator`, `2026-11-12_qi_six_magicW`, `2026-11-16_qi_six_budget`,
`2026-11-16_qi_six_shrink`, `2026-10-25_dh_control`, `2026-10-30_rung_x2`, `2026-10-26_kappa_resonance`; "golden" by
name: `2026-10-29_golden_cone`, `2026-10-29_phi_spiral`, `2026-10-31_golden_cx`, `2026-11-07_golden_arch_ground`,
`2026-11-07_golden_comb`, `2026-11-07_golden_split` (the last three found by folder name in this pass; not opened, so
whether any of them computes this form is not known here).
Not seen: `μ_G` at any level above 4.

## HYPOTHESIS
* **HP**: `μ_G(x) > 0` at every level `4 ≤ x ≤ x_res`.

## WHAT WOULD REFUTE IT
* RP: `μ_G(x) ≤ 0` at some level `x ≤ x_res`. (A window with negative golden form at a converged level: either the
  form as defined or computed is wrong, or `PFLevelG` fails there.)

## Verdict rule (any failed control makes the verdict inconclusive)
Positive if HP holds; negative if RP holds; inconclusive otherwise.
Reported with no verdict: `μ_G` and the second eigenvalue at every level; `x_res`; the first levels where `μ_G` falls
below `0.1`, `10⁻²`, `10⁻³`, `10⁻⁶`; `μ_G` at the integers `5 … 12`; every value above `x_res`.

## Controls
* C1 (the same object as the earlier run): `μ_G(4.0000)` equals the stored `m(4.0000)` to `10⁻³⁰`.
* C2 (the character): the script's `χ₅` at `1, 2, 3, 4, 5, 7, 9, 11` equals the Lean values of `chi5v_small`; asserted
  in the code at every run.
* C3 (basis size): `x_res ≥ 6`.
* C4 (nesting): `μ_G(x_{k+1}) ≤ μ_G(x_k) (1 + 10⁻³) + 10⁻⁹` for consecutive levels `≤ x_res`.
* C5 (precision): the levels `5, 8, 12` recomputed at `dps = 100` agree to relative `10⁻²⁰`.
* C6 (the prime terms): the same code with the weights of `ζ` (`F = Ar + Σ Pr_m`) at `J = 64` gives the stored
  `breathing_ladder` values at `x = 3.0000` (`9.4525002241992·10⁻⁴`) and `x = 4.0000` (`9.87048288900096·10⁻⁸`) to
  relative `10⁻⁶`.
* Internal: at every level the minimiser returned has pole moment, `‖·‖² − 1` and Rayleigh quotient minus `μ_G` below
  `10⁻³⁰` in absolute value.
A smoke test (`J = 8`, `cache12.json`, the level `x = 4.0000`, where the value is known) is run first and not kept.

## What the run does not show
* `μ_G(x)` is a minimum over a finite basis: an upper bound for the true infimum. A positive value is not a proof of
  `PFLevelG x`; each level is its own problem and no level follows from another.
* Nothing about levels above 12, where the terms at 16, 19, 25, 29, 31, … enter.
* The door needs every integer level `n ≥ 3`; that input is the Riemann hypothesis for `ζ` and for `L(·, χ₅)` together,
  which is stronger than the Riemann hypothesis.

Nothing computed; no generator yet.
