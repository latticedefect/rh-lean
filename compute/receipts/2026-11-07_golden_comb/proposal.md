# golden_comb — proposal (registered 2026-11-07, before any computation)

Tom: "Yes, register it" (the golden form through its first primes, after `golden_arch_ground`).

## Context
`golden_arch_ground` (4c150fec): on even photon-free windows the golden Weil form of `ζ · L(χ₅)` has minimum `2.703, 1.774, 1.301`
at levels 2, 3, 4 (no primes read: 2 and 3 are inert in `ℚ(√5)`, `GoldenRH.lean`). Above level 4 the golden comb enters with the
weights `Λ(m)(1 + χ₅(m))`: `2 log 2` at `m = 4`, `log 5` at `5`, `2 log 3` at `9`, `2 log 11` at `11`; `0` at `2, 3, 7, 8`.

## Disclosure
Nothing of this run has been computed. Seen before: `golden_arch_ground` (above) and `widen_budget` (ζ's even photon-free minimum
`λ_ζ(x)` at levels 2–41, J = 40, 60, 80; e.g. `λ_ζ(3) = 9.4533·10⁻⁴` at J = 60). I have not looked up widen_budget's `λ_ζ` at levels 5–11
before writing this; they will be read from its `data/widen_budget.jsonl` (J = 60, dps 150) for the comparison only.

## QUESTION
What is the golden form's even photon-free minimum at levels 4 to 11, and how does it compare with ζ's at the same levels?

## HYPOTHESIS
- H1: positive at every level 4–11. (By the Weil criterion for `ζ · L(χ₅)`, a negative would contradict RH for `ζ` or for `L(χ₅)`; a
  converged negative here would mean an error in the method, to be found before anything else.)
- H2: at every level 4–11 the golden minimum is at least 10 times ζ's `λ_ζ` at the same level (both as minima of the form over
  `‖g‖² = 1`; the golden form's kernel is `2k + log 5`, so this compares the forms as they are, not per unit of kernel).

## WHAT WOULD REFUTE IT
- H1: a converged negative golden minimum at some level 4–11.
- H2: some level 4–11 where the golden minimum is below `10 · λ_ζ`.

## Method (fixed before the run)
- `compute/sage/golden_comb/golden_comb.py` (this commit): widen_budget's `_task`, unchanged, with its `mangoldt` replaced by
  `m ↦ p^{1+χ₅(m)}` and `comb = 1/2`, so its level-`x` form is `arch − ∑_{m<x} Λ(m)(1+χ₅(m)) m^{−1/2} A(log m)`; the golden minimum
  is `2λ + log 5`. Cache: `golden_arch_ground`'s `polys 60` command, rerun (same script, same `J`).
- Rows: `n = 3, …, 10` (levels `n`, `n+1`, so 3 to 11), `J = 40, 60`, dps 100, N = 300.
- Validation (equal `J` this time): the `n = 3` row at `J = 60` must reproduce `golden_arch_ground`'s `J = 60` values
  `λ_arch(3) = 0.082503620520`, `λ_arch(4) = −0.154331518812` in every printed digit (the golden weights vanish below 4). Each level
  `4..10` appears twice (as `lam_m` of `n − 1` and `lam_n` of `n`); the two must agree.
- Convergence: absolute change of the golden minimum `J = 40 → 60` below `10⁻³` at each level.

## Verdict rule
- positive: validation reproduces, every level converged, H1 and H2 hold.
- negative: validation reproduces, every level converged, and H1 or H2 fails.
- inconclusive: anything else.
Numerical only; `GoldenRH` is stronger than RH.

## NODES
`RH.Golden.zeta_ne_zero_of_goldenRH`, intake `zq_switch/GoldenRH.lean` (context only; no statement edited).
