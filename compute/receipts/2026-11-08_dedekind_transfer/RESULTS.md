# dedekind_transfer — results

VERDICT: negative

The registered rule's report is `data/tables.md` (`VERDICT-RULE: negative`): K2 and K3 are each refuted at converged (sign-decided) steps.
Every control passed: the `ζ` reproduction (mode Z, `n = 2, 3, 4`, `J = 80`, dps 150) equals `widen_budget`'s `K2_min`, `K3_min`, `λ(n)`,
`λ(n+1)` in every stored digit (relative difference 0); the largest residual in any `ℚ(i)` row (`E_lit`, split and identity residuals, pole
moments of `g₀` and `h`, `‖g₀‖² − 1`) is 8.7e−100; `λK(n+1)` equals `dedekind_gaussian_ladder`'s at `x = 3 … 12` (relative difference 0).

| step n | χ₋₄(n) | term m = n | λK(n) | λK(n+1) | E_new | Δ_arch | Δ_old | λ_min K2 | λ_min K3 | K3 |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 0 | 2 (ramified, weight 1) | 2.480 | 1.507 | −0.0872 | +0.163 | 0 | −0.744 | **+1.126** | holds |
| 3 | −1 | 3 inert: weight 0 | 1.507 | 1.441 | 0 | −0.203 | +0.177 | −0.576 | **+0.649** | holds |
| 4 | 0 | 4 = 2² (weight 1) | 1.441 | 1.182 | −0.183 | −0.182 | +0.070 | −0.802 | **+0.345** | holds |
| 5 | +1 | 5 split: weight 2 | 1.182 | 0.3665 | −0.705 | −0.209 | +0.113 | −1.467 | −0.572 | refuted |
| 6 | 0 | none | 0.3665 | 0.0924 | 0 | −0.248 | −0.048 | −0.799 | −0.488 | refuted |
| 7 | −1 | 7 inert: weight 0 | 0.0924 | 0.0216 | 0 | −0.138 | +0.050 | −0.775 | −0.695 | refuted |
| 8 | 0 | 8 = 2³ | 0.0216 | 5.46e−3 | −0.0042 | −0.062 | +0.043 | −0.881 | −0.863 | refuted |
| 9 | +1 | 9 = 3² (weight 2) | 5.46e−3 | 1.78e−3 | −0.0037 | −0.028 | +0.025 | −1.124 | −1.119 | refuted |
| 10 | 0 | none | 1.78e−3 | 6.47e−4 | 0 | −0.014 | +0.011 | −0.825 | −0.823 | refuted |
| 11 | −1 | 11 inert: weight 0 | 6.47e−4 | 1.72e−4 | 0 | −0.0078 | +0.0067 | −0.775 | −0.774 | refuted |

(`J = 80`, dps 150. The `λ_min` of K2 and K3 move 1.4–5.8 % between `J = 60` and `80`; every sign is decided, `|value| > 10×` the
disagreement. `A0K_{n+1}` has exactly one negative eigenvalue at every step; `R(n+1) → −½`.)

## Reading (written after the run; the verdict above is the registered rule's)
- Narrow negative: these two matrix inequalities, on this basis, fail for the `ℚ(i)` form from step 5 on. It says nothing about other
  transfer arguments or about the `ℚ(i)` route as a whole.
- K3 (gap absorption, `W_{n+1}(g) ≥ W_n(Π_n g) − λK(n)‖Π_n g‖²`) **holds for `ℚ(i)` at the steps 2 → 3, 3 → 4, 4 → 5**, with margins 1.13,
  0.65, 0.35; for `ζ` it is refuted at every step, `n = 2` included (−0.231). This is the first step of either ladder in this repository at
  which a uniform transfer inequality holds numerically. It gives `λK(3), λK(4), λK(5) ≥ 0` from the level below, at levels that are already
  well conditioned (`λK ≈ 1.2 … 1.5`).
- K3 first fails at step 5, the first split prime: `5 = (2 + i)(2 − i)` enters with weight 2, `E_new = −0.705` (four times step 4's), and
  `λK` drops from 1.18 to 0.37. From step 6 on, `λK(n)` is too small to absorb anything and K3 ≈ K2 (both ≈ −0.8).
- K2 (projection monotonicity) is refuted at every step for `ℚ(i)` as for `ζ`, with `λ_min` of the same size (−0.58 to −1.47 against
  `ζ`'s −0.62 to −0.78): E2's mechanism (the cross term linear in the annulus part) does not depend on the field.
