# golden_arch_ground — proposal (registered 2026-11-07, before any computation)

Tom: "Yes, register it", "yeah maybe either last chance to find somethign and make progress".

## Context
`intake/raw/plans_2026-11-07/zq_switch/GoldenRH.lean` (commit 8ffc9165): the prime weights of `ζ · L(χ₅)` (the sealed door
`RH.Golden.zeta_ne_zero_of_goldenRH`) are `Λ(n)(1 + χ₅(n))`, zero at the inert primes 2 and 3; on level-`x` windows with `x ≤ 4` the
golden comb reads nothing (`goldenComb_eq_zero`) and the golden Weil form is `2M₀² + (1/π)∫ĝ²(2k + log 5)` (`goldenWeilForm_le_four`).
On even photon-free level-`x` windows (`x ≤ 4`) it equals `2 A(g) + (log 5) ‖g‖²`, `A(g) = (1/π)∫₀^∞ ĝ² k`. So the golden form is
positive there iff `λ_arch(x) ≥ −(log 5)/2 = −0.804719…`, where `λ_arch(x) = min A(g)/‖g‖²` over even photon-free level-`x` windows.

## Disclosure
Nothing of this run has been computed. Seen before: `2026-11-01_widen_budget` (the same script, comb weight 1): the even photon-free
minimum of `weilForm` at level 3 is `λ(3) = 9.451·10⁻⁴`. No archimedean-only (comb weight 0) minimum at levels 3 or 4 has been
computed in this repository. My own lossy Lean-side bound (zq_switch/NOTES.md) is `λ_arch(4) ≥ −2.07`, which decides nothing.

## QUESTION
Is `λ_arch(4) ≥ −(log 5)/2`, i.e. is the golden Weil form positive on even photon-free windows at every level up to 4?

## HYPOTHESIS
H: `λ_arch(4) > −(log 5)/2`, with `λ_arch` decreasing in the level (`λ_arch(2) ≥ λ_arch(3) ≥ λ_arch(4)`).

## WHAT WOULD REFUTE IT
- `λ_arch(4) < −(log 5)/2`, converged (below): the golden form is not positive at level 4 on even photon-free windows; its first
  rung then lies below 4.
- `λ_arch` not monotone in the level: the computation is wrong (smaller windows sit inside larger ones), stop.

## Method (fixed before the run)
- Script `compute/sage/widen_budget/widen_budget.py` (commit a5fd555a lineage, unchanged): `polys` stage at `J = 60`, then
  `run <cache> <out> 40,60 100 300 0 2,3` (comb weight `0`: the archimedean-only photon-free form; `n = 2` gives levels 2 and 3,
  `n = 3` gives levels 3 and 4), and the validation `run <cache> <out> 60 100 300 1 2` (comb weight 1, must reproduce
  `λ(3) = 9.451·10⁻⁴` of widen_budget to the printed digits).
- Read `lam_n` (level `n`) and `lam_m` (level `n+1`) from each row; `λ_arch(3)` appears twice (n = 2's `lam_m`, n = 3's `lam_n`) and
  must agree.
- Convergence: relative change of `λ_arch(4)` between `J = 40` and `J = 60` below `10⁻³`.

## Verdict rule
- positive: validation reproduces `λ(3)`, `λ_arch(4)` converged and `> −(log 5)/2`.
- negative: validation reproduces `λ(3)`, `λ_arch(4)` converged and `< −(log 5)/2`.
- inconclusive: anything else (validation fails, not converged, or the two `λ_arch(3)` disagree).
A positive is numerical only: it says the golden form's base reaches level 4 on even photon-free windows. It is not a proof, and
`GoldenRH` is stronger than RH (it also asks RH for `L(χ₅)`).

## NODES
`RH.Golden.zeta_ne_zero_of_goldenRH`, intake `zq_switch/GoldenRH.lean` (context only; no statement edited).
