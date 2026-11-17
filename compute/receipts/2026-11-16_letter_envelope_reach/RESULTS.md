# letter_envelope_reach — results (2026-11-16)

VERDICT: positive

Controls: C1_resid 4.5944e-50, C2_rel 2.34e-47, C3_rel 1.1586e-5, C4_abs 0.0, C5 {"3.0000": {"reach_J64": 30.0, "reach_J80": 30.0}, "4.0000": {"reach_J64": 30.0, "reach_J80": 30.0}}, C3 detail {"0.75": {"rel_with_tail": "1.1586e-5", "rel_window_only": "0.0014029"}, "(0.75+5j)": {"rel_with_tail": "2.376e-6", "rel_window_only": "0.0020583"}} (C1_pass True, C2_pass True, C3_pass True, C4_pass True, C5_pass True)

HR True (min of reach_1(0.75, x) over 3.5 ≤ x ≤ 4: 30.0); HG True (median 30.0 on [3.5, 4] against 30.0 on [2.5, 3]); RR False (reach_1(0.75, 4) = 30.0).

## Reach (height up to which r < threshold holds without a break), every tenth level

| x | d | L² bound's reach (0.75) | reach_1: σ=0.55 | 0.6 | 0.75 | 0.9 | reach_½ (0.75) | reach_0.1 (0.75) | first break at 0.75: τ, r, |ζ| | max|ε| to 10, 14, 20 (0.75) | max tail/S (0.75) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1.5000 | 1.203e-01 | 16.75 | 14.0 | 14.0 | 14.25 | 14.25 | 12.5 | 9.0 | 14.5, 1.06, 0.325 | 0.17, 7.02, 7.6 | 5.6 |
| 1.6250 | 7.709e-02 | 15.0 | 14.0 | 14.0 | 14.0 | 14.25 | 12.75 | 9.75 | 14.25, 1, 0.199 | 0.115, 5.31, 5.78 | 6.48 |
| 1.7500 | 4.364e-02 | 14.25 | 14.0 | 14.0 | 14.0 | 14.25 | 13.25 | 10.5 | 14.25, 1.04, 0.199 | 0.0724, 3.2, 3.5 | 6.13 |
| 1.8750 | 2.164e-02 | 14.0 | 14.0 | 14.0 | 14.0 | 14.25 | 13.75 | 11.75 | 14.25, 1.06, 0.199 | 0.0353, 1.46, 1.61 | 4.64 |
| 2.0000 | 1.376e-02 | 13.75 | 14.0 | 14.0 | 21.0 | 21.25 | 14.0 | 12.5 | 21.25, 1, 0.327 | 0.0331, 0.693, 1.04 | 5.69 |
| 2.1250 | 1.114e-02 | 13.75 | 14.0 | 21.0 | 21.0 | 21.25 | 20.0 | 13.0 | 21.25, 1.08, 0.327 | 0.0296, 0.355, 0.827 | 5.23 |
| 2.2500 | 6.494e-03 | 14.0 | 21.0 | 21.0 | 21.0 | 21.25 | 20.25 | 13.5 | 21.25, 1.19, 0.327 | 0.0192, 0.159, 0.535 | 4.04 |
| 2.3750 | 3.452e-03 | 20.25 | 21.0 | 21.0 | 21.0 | 25.25 | 20.75 | 18.75 | 21.25, 1.17, 0.327 | 0.0108, 0.0632, 0.282 | 2.78 |
| 2.5000 | 2.060e-03 | 20.25 | 21.0 | 21.0 | 25.0 | 25.25 | 21.0 | 19.75 | 25.25, 1.25, 0.411 | 0.00708, 0.0262, 0.131 | 2.16 |
| 2.6250 | 2.041e-03 | 20.0 | 25.0 | 25.0 | 25.0 | 30.0 | 24.75 | 20.25 | 25.25, 1.05, 0.411 | 0.00834, 0.0209, 0.0792 | 1.7 |
| 2.7500 | 2.813e-03 | 19.5 | 25.0 | 25.0 | 30.0 | 30.0 | 29.0 | 20.5 | none to 30 | 0.0124, 0.0289, 0.0862 | 1.22 |
| 2.8750 | 2.706e-03 | 19.25 | 30.0 | 30.0 | 30.0 | 30.0 | 29.25 | 22.75 | none to 30 | 0.0123, 0.0288, 0.0831 | 0.911 |
| 3.0000 | 1.073e-03 | 20.0 | 30.0 | 30.0 | 30.0 | 30.0 | 29.75 | 24.5 | none to 30 | 0.005, 0.0116, 0.0335 | 0.565 |
| 3.1250 | 9.289e-04 | 20.0 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 28.0 | none to 30 | 0.00439, 0.00982, 0.025 | 0.301 |
| 3.2500 | 9.438e-04 | 19.75 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 28.75 | none to 30 | 0.00452, 0.00995, 0.0237 | 0.149 |
| 3.3750 | 1.057e-03 | 19.75 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 29.0 | none to 30 | 0.00514, 0.0113, 0.0264 | 0.0632 |
| 3.5000 | 1.037e-03 | 19.5 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 29.5 | none to 30 | 0.00511, 0.0112, 0.0263 | 0.0162 |
| 3.6250 | 6.798e-04 | 19.75 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | none to 30 | 0.0034, 0.00746, 0.0175 | 0.00226 |
| 3.7500 | 3.194e-04 | 20.25 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | none to 30 | 0.0016, 0.00345, 0.0077 | 0.00619 |
| 3.8750 | 6.208e-04 | 19.75 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | none to 30 | 0.00314, 0.00671, 0.0147 | 0.00547 |
| 4.0000 | 7.795e-04 | 19.5 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | 30.0 | none to 30 | 0.00399, 0.00859, 0.0192 | 0.00132 |

## Post hoc (read from `data/levels.jsonl` after the verdict; not part of it)

* **The reach is cut off by the grid, not measured, from level 2.64 up.** On σ = 0.75 no break occurs up to height 30 at 110 of the
  201 levels (every `x ≥ 2.6375`; on σ = 0.55 every `x ≥ 2.7875`, 98 levels). So HR holds with the reach at the grid's cap, and HG
  holds only as the equality 30 = 30 of two capped medians: it says nothing about growth on `[2.5, 4]`.
* **Where it breaks, it breaks just past a zero of ζ.** The first break on σ = 0.75 is at height 14.25 or 14.5 (37 levels), 21.25 or
  21.5 (37 levels), 25.25 (17 levels): the grid points after `γ₁ = 14.13`, `γ₂ = 21.02`, `γ₃ = 25.01`. As the level rises the reach
  steps from one zero to the next. The fourth zero is at `30.42`, above the grid, so whether the levels in `[2.64, 4]` break there
  was not measured.
* **The additive estimate "height about 8" in the proposal was wrong.** The `L²` bound's own reach on σ = 0.75 is between 13.75 and
  20.25 at every level `x ≥ 2` (19.5 at level 4). The transform falls more slowly off the critical line than the estimate assumed:
  at level 4 on σ = 0.75, `|F|` is `10^−0.88`, `10^−2.61`, `10^−3.16`, `10^−5.24` of its largest value at heights 10, 14, 20, 30.
  On σ = 0.55 the `L²` bound's reach at level 4 is 14.0 (it stops at the dip of `|F|` beside the first zero).
* **Past the `L²` bound's reach the difference does scale with the transform.** At level 4, σ = 0.75, height 30: `r = 0.050` while
  `|F|` is `10^−5.24` of its largest value, so the true difference is about `3·10⁻⁷` of that value, against about `10⁻³` allowed by
  the `L²` bound. Over the 41 levels of `[3.5, 4]`, `reach_0.1(0.75)` is between 29.5 and 30.
* **The factor is not constant in height.** At level 4 on σ = 0.75, `max |ε|` up to heights 5, 10, 14, 20, 30 is `5.8·10⁻⁴`,
  `4.0·10⁻³`, `8.6·10⁻³`, `1.9·10⁻²`, `5.2·10⁻²`; over `[3.5, 4]` the value up to height 30 is between `0.026` and `0.141`.
* **Under 1 is not close.** At the levels that have only just stopped breaking, `r` at height 30 on σ = 0.75 is `0.69` (level 2.75)
  and `0.51` (level 3); it is `0.12` at level 3.5 and `0.050` at level 4.
* Every grid point at every level is resolved (above the `10⁻¹²` floor).

## What this does and does not say
* Registered verdict: positive, all five controls passing.
* On the stored levels and a grid of step 0.25 up to height 30, off the critical line, the ground state's transform and the
  transform of the whole `ℰ(h_λ)` differ by a factor that is within a few per cent at levels 3.5 to 4, at heights where the transform
  itself has fallen by five orders of magnitude. The mismatch is not additive at the size of the `L²` distance.
* It is computed with ζ itself on a grid, at levels up to 4 and heights up to 30. It is not the hypothesis of the pointwise door,
  which needs the inequality at every height, at some level; here every level below 2.64 breaks at a zero it does not resolve, and
  the levels above were not followed past the third zero.
