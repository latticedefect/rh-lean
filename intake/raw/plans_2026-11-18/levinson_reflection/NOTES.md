# levinson_reflection: the Levinson recursion as a route (2026-11-18)

Tom: "Yes, build it", answering "Build the reflection-coefficient (Levinson recursion) route in Lean?". It follows
`plans_2026-11-18/two_block_n3/` NOTES, "The step, direction by direction". There, every splitting of the step is a
Cauchy–Schwarz inequality whose ratio is 1 (Levinson's `Cross`) or tends to 1 (the shell). On the translates of one bump the
recursion makes the step exact: adding one translate asks one number to lie in `(−1, 1)`.

## What is in Lean

`Reflection.lean`, namespace `RH.LevinsonReflection`. The output is in `Reflection.out`: 0 errors, and each of the 23 printed
declarations is on `[propext, Classical.choice, Quot.sound]`. The run:
`lake env lean intake/raw/plans_2026-11-18/levinson_reflection/Reflection.lean`. `scratch/PartA.lean` is the matrix part on
its own, from before it was copied in.

**Part A: Toeplitz matrices, for any real sequence `t`.**
- `toep N t`: the `N × N` matrix `t(|i − j|)`.
- `posDef_fromBlocks₁₁`: the strict Schur complement. If `A` is positive definite, then `fromBlocks A B Bᴴ D` is positive
  definite iff `D − Bᴴ A⁻¹ B` is. Mathlib has only the semidefinite form.
- `pred`, `err`, `innov`, `refl`. Let `A = toep k t`, `u_i = t(i + 1)`, `v_i = t(k − i)`. Then
  - `err k t = t(0) − uᵀA⁻¹u`, the prediction error;
  - `innov k t = t(k + 1) − uᵀA⁻¹v`;
  - `refl k t = innov / err`, the reflection coefficient. It is the middle Schur complement of `toep (k + 2) t`, and
    persymmetry (`pred_persymm`) makes the two ends' errors equal.
- `posDef_toep_succ_iff`: given that `toep k t` is positive definite, `toep (k + 1) t` is positive definite iff `0 < err k t`.
- `posDef_toep_two_iff`: given the same, `toep (k + 2) t` is positive definite iff `0 < err k t` and `innov² < err²`.
- `posDef_toep_iff`: `toep (N + 1) t` is positive definite iff `0 < t 0` and `|refl k t| < 1` for every `k < N`.

**Part B: the stationary Weil form on translates.** This part uses the frozen `weilS`, `weilSB` and `IsBump` of
`Def_U63_LevinsonStep`, and the sealed `weilS_quad`, `weilS_shift` and `weilS_add_smul`.
- `weilSB` is symmetric and bilinear on bumps (`weilSB_add_right`, from four instances of `weilS_quad` at `t = 2`).
- `weilS_sum`: the form of a finite combination of bumps is its Gram sum.
- Translates and their sequence:
  - `trans g δ i = shift (iδ) g`;
  - `tseq g δ m = weilSB g (trans g δ m)`;
  - `weilSB_trans`: the Gram entry of two translates is `tseq` at the difference of their lags (translation invariance).
- `weilS_span`: `weilS (Σ c_i · trans g δ i) = cᵀ · toep N (tseq g δ) · c`.
- `spanPos_iff_refl`: the form is positive on the span of the first `N + 1` translates iff `0 < tseq g δ 0` and
  `|refl k (tseq g δ)| < 1` for every `k < N`.
- `spanPos_succ_iff`: suppose the form is positive on `N + 1` translates. Then it is positive on `N + 2` translates iff
  `|refl N (tseq g δ)| < 1`. This is the step: one more translate, one number.

**Part C: the door.**
- `SpanDetects gen`. Take any `L > 0` and any bump `u` on `[0, L]` with `weilS u < 0`. Then there are a spacing `δ > 0` and a
  finite combination of translates of `gen δ`, spaced `δ` apart, on which the form is negative.
- `statPos_of_reflections` and `riemannHypothesis_of_reflections gen hgen hd hr : RiemannHypothesis`. They go through the
  sealed `stability_of_statPos`, `stability_iff_rh`, `leaf_of_thesisRH` and `riemann_hypothesis_of_zeta_ne_zero`.

## The two open inputs

1. **The reflection bounds**, `hr`. For every `δ > 0`, `0 < tseq (gen δ) δ 0` and `|refl k (tseq (gen δ) δ)| < 1` at every lag
   `k`. This is RH-strength. By `spanPos_iff_refl` it is strict positivity of the stationary form on the translate spans.
   RH gives `≥ 0` (sealed `rh_iff_statPos`). Strictness would come from the zero count: the transform of a nonzero bump has
   exponential type, so it cannot vanish at every zero. That step is not in Lean.
2. **`SpanDetects gen`**, `hd`. This is an approximation statement and is not RH-strength. It is not proved.
   - It has content because `gen` is one generator per spacing, the same for every `u`. With `N = 0` and `gen` allowed to
     depend on `u`, the door would collapse to `StatPos`.
   - `IsBump` asks for `C^∞`, so the cubic B-spline of the record (next section) is not an admissible generator.
   - A smooth generator with the Strang–Fix conditions is a B-spline convolved with a smooth mollifier. Its transform keeps the
     B-spline's zeros at `2πℤ \ {0}`, so its translates reproduce polynomials up to degree 3 and quasi-interpolate.
   - What a proof would need: these quasi-interpolants converge to `u` in a norm in which `weilS` is continuous on bumps of
     bounded support. For example, `H¹` would do: the arch term needs `∫|û|² log τ`, the comb is a finite sum of
     autocorrelations, and the pole term is an `L¹` moment.
   - Neither step is written. No quick test of the convergence was run.

## The record on this idea

Looked up: `compute/INDEX.md`, `dag/STATE.md` (§4, Levinson row; §10, step table), `LIVE_PROOF.md` §8.

- `2026-11-04_weil_levinson`: Levinson's recursion on translates of a cubic B-spline, in floats.
- `2026-11-13_prime_innovation` (MIXED; H1, the float picture, POSITIVE): the same recursion in exact arithmetic, with the
  pole included.
  - At spacing `δ = 0.004` the lags run to `log 25` (805 lags). There, the largest `|γ|` in each block between consecutive
    integers is at most `0.225` (at `n = 11`), and each block keeps a fraction `0.87`–`0.98` of the prediction error.
  - What shrinks is the error itself, `E_k = t(0) Π (1 − γ_j²)`: `E_last/T(0) = 4.29·10⁻³` at the last lag.
  - So the step's per-lag condition `|γ_k| < 1` has room of about `0.77` at every measured lag. The level margins `λ(n)`, by
    contrast, are near `10⁻⁷` at `n = 4`.
  - Those numbers belong to the B-spline, which is not an admissible `gen` here.
- `scratch/refl_check.py` (quick test): on 200 random positive definite sequences of length 3 to 12, the Lean formula for
  `refl` (middle Schur complement) equals the Levinson–Durbin coefficients to `1.39·10⁻¹⁷`. Positive definite ⇔ the bounds,
  in every case. Output: `scratch/refl_check.out`.

Not read for this pass: `literature/` on Szegő's theorem and orthogonal polynomials on the unit circle. Those relate the
reflection coefficients' decay to the spectral measure.

## Where it sits

- It is the Levinson route (`RH.LevinsonStep`) with the step made exact on one family of test functions. Positivity on all
  bumps is traded for positivity on translate spans, plus `SpanDetects`.
- Its open input is a sequence of numbers, each needing room in `(−1, 1)`. In the other splittings it is a sequence of
  Cauchy–Schwarz ratios with no room.
- Nothing here is sealed.
