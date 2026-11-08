# dedekind_gaussian_ladder — results

VERDICT: inconclusive

The registered rule's report is `data/tables.md` (`VERDICT-RULE: inconclusive`): the rule needs both `λ(x)` and `λ^K(x)` converged
(relative change ≤ 5e−4, `J = 60 → 80` and dps 100 → 150) at the levels 3–6, and `ζ`'s own `λ(x)` is converged only at `x = 3`
(`widen_budget` recorded the same: `λ(4)` moves 2.3e−3 between `J = 60` and `80`). Every control passed: `λ^K(x) ≥ λ(x)` at every level;
`λ(3, 4, 5, 6)` reproduce `widen_budget` (9.4510e−4, 9.8549e−8, 3.1263e−12, 8.1821e−17 against 9.451e−4, 9.855e−8, 3.126e−12, 8.182e−17);
the two `arch_χ` matrices agree to 1.1e−99 (dps 100) and 6.4e−150 (dps 150); `k_χ − k − π sech(πτ) − log 4` is 5.3e−51 at all 20 points.
dps 100 and 150 agree in every printed digit at `J = 80`.

| x | primes m < x (χ₋₄(m)) | λ(x), ζ | λ^K(x), ℚ(i) | λ^K / λ | λ^χ(x), L(χ₋₄) alone | ΔJ λ^K | ΔJ λ |
|---:|---|---:|---:|---:|---:|---:|---:|
| 3 | 2(0) | 9.4510e−4 | 1.5075 | 1.6e3 | 6.954e−2 | 1.4e−6 | 2.4e−4 |
| 4 | 2(0), 3(−1) | 9.8549e−8 | 1.4407 | 1.5e7 | 7.488e−3 | 6.1e−8 | 2.3e−3 |
| 5 | 2, 3, 4 | 3.1263e−12 | 1.1820 | 3.8e11 | 4.889e−4 | 1.6e−5 | 6.2e−3 |
| 6 | 2, 3, 4, 5(+1) | 8.1821e−17 | 0.36647 | 4.5e15 | 3.037e−5 | 2.5e−4 | 4.1e−3 |
| 7 | 2, 3, 4, 5 | 1.0528e−21 | 0.092379 | 8.8e19 | 1.980e−6 | 4.0e−4 | 2.3e−2 |
| 8 | 2, 3, 4, 5, 7(−1) | 1.3682e−26 | 0.021591 | 1.6e24 | 9.895e−8 | 4.3e−4 | 2.9e−2 |
| 9 | … 7, 8 | 1.2765e−31 | 5.4596e−3 | 4.3e28 | 5.019e−9 | 6.6e−4 | 8.3e−2 |
| 10 | … 8, 9(+1) | 1.4144e−36 | 1.7822e−3 | 1.3e33 | 3.070e−10 | 4.7e−4 | 0.54 |
| 11 | … 9 | 1.2186e−41 | 6.4689e−4 | 5.3e37 | 1.494e−11 | 1.3e−3 | 11 |
| 12 | … 9, 11(−1) | 1.2090e−46 | 1.7241e−4 | 1.4e42 | 7.685e−13 | 1.6e−3 | 3.5e3 |

(`J = 80`, dps 150; `ΔJ` the relative change from `J = 60` to `80` at dps 100. `λ^χ` has no pole constraint.)

## Reading (written after the run; the verdict above is the registered rule's)
- The `ℚ(i)` minimum is converged where `ζ`'s is not: `λ^K` moves ≤ 5e−4 from `J = 60` to `80` at `x = 3 … 8` and 10, while `λ` moves
  2.3e−3 already at `x = 4` and by factors from `x = 10`. The rule as registered tied the verdict to `ζ`'s convergence; that was the wrong
  gate for the question, and it is left as registered.
- Both minima are Galerkin (Rayleigh–Ritz) minima over nested spaces `V_60 ⊂ V_80`, so each decreases with `J` toward the true infimum
  from above (observed: `λ(J=60) ≥ λ(J=80)` and `λ^K(J=60) ≥ λ^K(J=80)` at every level). The true `λ(x)` is therefore at most the
  `J = 80` value, and where `λ^K` is converged the true ratio is at least the tabled `λ^K/λ`: ≥ 1.6e3 at level 3, ≥ 1.5e7 at level 4,
  growing to ≥ 1.6e24 at level 8. This is an argument, not the registered criterion.
- The `ℚ(i)` ladder decays by a factor 1.05 to 4.3 per level (`1.51 → 1.44 → 1.18 → 0.37 → 0.092 → 0.022 → 5.5e−3 → 1.8e−3 → 6.5e−4 →
  1.7e−4`); `ζ`'s by about 1e5 per level. Neither stays bounded away from 0, as expected: the infimum over ever wider windows tends to 0.
- Level 3: `λ^K(3) = 1.5075`, above the hand bound `2λ(3) + log 4 − √2 log 2 = 0.40793` (now a Lean identity up to Cauchy–Schwarz:
  `archKernelChi_sub_archKernel`, `weilFormK_three`).
- `λ^χ(x) > 0` at every level (the Weil form of `L(·, χ₋₄)` alone, unconstrained), consistent with GRH for `L(·, χ₋₄)` at these heights.
- What this does not touch: the door from `PFLevelK` at every level to `ζ_{ℚ(i)}` zero-free (not built), and the `ℚ(i)` analogue of
  `widen_core`. RH for `ζ_{ℚ(i)}` is stronger than RH.
