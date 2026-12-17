# wilson_hecke — results (2026-12-16)

VERDICT: positive

Seth Schultz's chain `0 < W_k < H_k < W₁^k` (spin ½ matched, `r1 β = sech η`) holds at every one of 9,499 grid points
(`β = 10⁻⁴..10⁴`, 161 values, `k = 2..60`, 50 digits). The half `H_k < W₁^k` is a theorem in the tree
(`RH.WilsonHecke.edge_lt_decayRatio_one_pow`, `edge_lt_wilson_one_pow`); the half `0 < W_k < H_k` is numerical only
(`RH.WilsonHecke.WilsonBelowEdge`, stated, not proved). No stop: every Lean statement checked holds.

| check | failures | tightest case |
|---|---|---|
| `0 < W_k` | 0 / 9,499 | smallest `W_k` ≈ 2.0e−324 at `β = 10⁻⁴`, k = 60 (≈ `β^k/(k + 1)!`) |
| `W_k < H_k` | 0 / 9,499 | relative margin 5.0e−9 at `β = 10⁴`, k = 2 |
| `H_k < W₁^k` (Lean) | 0 / 9,499 | relative margin 5.0e−5 at `β = 10⁴`, k = 2 |
| step `W_k/W_{k−1} < H_k/H_{k−1}` | 0 / 9,499 | relative margin 5.0e−9 at `β = 10⁴`, k = 2 |
| step `H_k/H_{k−1} < W₁` (Lean, `heckeEdge_succ_lt`) | 0 / 9,499 | relative margin 5.0e−5 at `β = 10⁴`, k = 2 |
| `B_k(η) sinh η = sinh((k + 1)η)` (Lean, `boostChar_mul_sinh`) | — | max relative error 1.3e−48 |
| `(k + 1) coshᵏ η ≤ B_k(η)` (Lean, `boostChar_ge_pow`) | 0 / 9,499 | |

Both margins shrink as `β → ∞` (`η → 0`): `H_k − W_k` is fourth order in `η`, `W₁^k − H_k ≈ k(k − 1)η²/6` second
order.

**The `η⁴` coefficient is derived** (the earlier receipt's post-hoc fit): from the asymptotic series of `I_ν(x)`,
`x = 2β`, `t = 1/x`, with `η² = 3t + 3t² + O(t³)`, `W_k − H_k = −k(k − 1)(k + 2)(k + 3) t²/20 + O(t³)`, so

  `W_k − H_k = −k(k − 1)(k + 2)(k + 3) η⁴/180 + O(η⁶)`

for symbolic `k` (sympy; the series is asymptotic, so this is a formal derivation of the leading term, not a bound).
Values k = 2..8: −2/9, −1, −14/5, −56/9, −12, −21, −308/9; the first five are the earlier receipt's fits at q = 1.0001.

**Consistency with `2026-12-14_hecke_angle_law`**: at `β*(q)`, q = 2, 3, 5, 7, the Wilson ratios of that receipt's table
are reproduced to 6 decimals (all 13 rows).

Read: past spin ½ the one-link Wilson ratio sits strictly between 0 and the Hecke edge, and the Hecke edge strictly below
the spin-½ ratio's powers; in one step: `W_k/W_{k−1} < H_k/H_{k−1} < W₁`. The right-hand inequality is proved in Lean by
`tanh(jη) ≤ j tanh η`. The left-hand one would follow from the step form, which held at every grid point; its proof
needs Bessel-ratio facts (`I_{ν+1}/I_ν` against `((ν + 1)/ν) sinh(νη)/sinh((ν + 1)η)`) the tree does not have. Whether
the inequality is new to the literature was not checked.
