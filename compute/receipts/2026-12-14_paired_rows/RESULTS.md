# paired_rows — results (2026-12-14)

VERDICT: POSITIVE

All three parts came out as the proposal said. No refutation, no stop.

Proved in Lean (`RH.TensorPhysics`, now 23 theorems, standard axioms):
- `separate_phases`: the identity;
- `separate_exp`: the factorisation of the phases;
- `pair_coeff_valuation`: the pairing coefficient's valuation is the digit sum over `p − 1`.

## (1) The separation identity and the phases

- The polynomial identity holds for `(a, b) = (1,1), (1,2), (2,3), (3,1)`.
- The factorisation `e(−(u − S^a x)(v − S^b yη))·e(S^{a+b}xyη) = e(−uv)·e(S^a xv)·e(S^b yηu)` holds coefficientwise through
  total degree 9, with `π` an indeterminate, for `(a, b) = (1,1), (1,2)`.

## (2) The paired rows: local against geometric pressure

The gap `R_H − R_P` was computed exactly by the base-`p` digit product. It agrees with the direct sum over degrees to
`6.7e−40` at `t = 1, 10` (`p = 2, 3, 7`), and is nonnegative at every point.

`t·gap/log(2 + t)` (with `c = 1`; their lemma bounds `t·gap/log(2 + t)` by a constant):

| p | e₀ | t = 1 | 10² | 10⁴ | 10⁶ | 10⁸ | 10¹⁰ | 10¹² |
|---|---|---|---|---|---|---|---|---|
| 2 | 1 | 0.196 | 0.521 | 0.512 | 0.508 | 0.506 | 0.505 | 0.504 |
| 3 | 1 | 0.182 | 0.515 | 0.509 | 0.506 | 0.504 | 0.504 | 0.503 |
| 7 | 1 | 0.136 | 0.494 | 0.498 | 0.498 | 0.499 | 0.499 | 0.499 |
| 1009 | 1 | 0.004 | 0.147 | 0.376 | 0.459 | 0.412 | 0.451 | 0.480 |

The sharper form holds:
- **The gap is `(c/2)·log(t/e₀) + κ_p`.** For `p = 2`, `t·gap − ½ log t` is `0.45704`, `0.11047`, `−0.23610` at
  `e₀ = 0.5, 1, 2`, constant to five digits from `t = 10⁴` to `10¹²`. Those three values differ by exactly
  `½ log 2 = 0.34657`. So the constant in their `O(t^{−1} log t)` is `c/2`, set by the mean base-`p` digit `(p−1)/2`, and
  `κ₂ = 0.11047`.
- **Post hoc, not in the proposal: `κ_p` wobbles log-periodically in `t`, with period `log p`.**
  - The amplitude is about `±0.0003` at `p = 3`, `±0.002` at `p = 5` and `±0.008` at `p = 7`.
  - At `p = 1009` it is `±0.4`. The period is three decades (`log 1009 ≈ 3 log 10`), so sampling every two decades
    cycles `t·gap − ½ log t` through `−0.99`, `−1.04`, `−0.27` (`t = 10², 10⁴, 10⁶`, and again at `10⁸, 10¹⁰, 10¹²`;
    `e₀ = 0.5`).
  - Reading, not tested: every digit position opens one period of the dilation by `p`, a boost of rapidity
    `2η_p = log p` (`RH.TensorPhysics.band_logLength`).

So the paired rows cost, at the place `p`, a carry count: the digit sums of the degrees they pair. The cost is half a
`log p` per base-`p` digit position, which is why their pressures agree up to `O(t^{−1} log t)`.

## (3) Alpöge's side: near-orthogonality at the archimedean place

| rows | size | log\|det\| | Σ log‖row‖ | Hadamard gap | v₂(det) |
|---|---|---|---|---|---|
| codeMat 1 … 6 (the code chain, ±1 Sylvester) | 2 … 64 | 0.693 … 133.084 | equal | 0 (to 10⁻⁷²) | 1, 4, 12, 32, 80, 192 = m·2^{m−1} |
| Vandermonde 1..N, N = 5 … 80 | | 5.66 … 9295.5 | 20.2 … 21622.7 | 14.5 … 12327.2 | |

The Vandermonde gap per `N² log N` is `0.362, 0.384, 0.408, 0.427, 0.440`.

**The record's code chain is exactly orthogonal.** Hadamard's inequality is an equality for it, and its whole depth sits at
the place 2, `m·2^{m−1}`. This is Alpöge's `LinkS` with no loss and `LinkG` at one prime: the extreme where the archimedean
pairing costs nothing.

**Stepanov's Vandermonde rows are the other extreme:** the Hadamard bound overshoots by `≈ 0.44 N² log N`, more than the
determinant itself (the `alpo_skeleton` quick test reproduced).

## Not computed

- The paired rows with taps (profiles with more than one affine piece), and the substitutions `u ← u − S^a x`,
  `v ← v − S^b yη` inside a pressure (their "Invariance under the two substitutions").
- Alpöge's lifted rows themselves: his tree is not in this checkout (`intake/raw/plans_2026-11-20/alpo_skeleton/FILL5.md`).
