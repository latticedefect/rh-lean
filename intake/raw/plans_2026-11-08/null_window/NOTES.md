# Route 1 (null window at the critical level), first steps — 2026-11-08

Tom: "look for non obvious away to get there", "Yes, start it". Intake only: nothing here is in `Theorems/`,
`dag/nodes.yaml` or the lock. `NullWindow.lean` (12 theorems; `lake env lean`, no errors, output in `NullWindow.out`;
`#print axioms` `[propext, Classical.choice, Quot.sound]` for all four headline theorems). Built on the frozen
`RH.Paths.FirstFailure.first_failure`, `RH.Thesis.CC.integrable_mul_cont`, `RH.Bet.integrableOn_sq_arch`,
`RH.ArchEnclosure.continuous_archKernel`.

## The route

If RH fails, find the first place where positivity of the Weil form breaks; there the form has a null window, which
satisfies an exact equation; show that equation forces the null window's transform to have only real zeros, while the
failure needs an off-line zero. This file proves the first three structural pieces.

## Proved

- `weilForm_add`: for windows `g, h` of one level and any `c`, `W_x(g + c h) = W_x(g) + 2c B_x(g, h) + c² W_x(h)`, with the
  explicit polarisation `B_x(g, h) = 2 M₀(g) M₀(h) + (1/π)∫₀^∞ ĝ ĥ k − Σ_{n≤x} Λ(n) n^{-1/2} (C_{g,h} + C_{h,g})(log n)`,
  `C_{g,h}(u) = ∫ g(w) h(w + u) dw` (`cross`). Windows of a level are closed under `g + c h` (`isWindow_add`), the pole
  moment and the cosine transform are linear, `ĝ ĥ k` is integrable (`integrableOn_cross_arch`).
- `critical_level`: if RH fails there are `n ≥ 2` and `y* ∈ [n, n + 1]` such that the fixed form `W_n` is `≥ 0` on
  photon-free windows of every level `y ∈ [n, y*)` and fails at every level `y > y*` (`PosAt n y`). From `first_failure`
  (`PFLevel n` holds, `W_n < 0` on some photon-free `(n + 1)`-window), monotonicity in the level (`posAt_mono`) and
  `y* = sup`. Between `n` and `n + 1` the form is the same functional; only the support of the windows grows.
- `euler_lagrange`: if `W_x ≥ 0` on photon-free windows of level `y` and a photon-free window `g*` of level `y` has
  `W_x(g*) = 0`, then `B_x(g*, h) = 0` for every photon-free window `h` of level `y` (the quadratic `2cB + c²Q ≥ 0` for all `c`).
- `route1_skeleton`: the two together, from `¬ RiemannHypothesis`.

## Part A, positivity at the critical level (Tom: "Yes, existence", "you are capable of doing both to be honest with you")

- `dil_window`: dilating a level-`y` window by `0 < λ ≤ 1` gives a window of level `y^λ`.
- `tendsto_weilForm_dil`: `W_x(g(·/λ)) → W_x(g)` as `λ → 1`, from the sealed `RH.Hammer.WidenHammer.weilForm_dilate` and
  continuity of its three terms (`continuousAt_moment`, `continuousAt_archDil`, `continuousAt_combAt`), dominated by
  `M (1 + u²)⁻¹` through the sealed decay `RH.FreeItems.cosTransform_decay` (`|ĝ(r)|(1 + |r|)³ ≤ C`) and
  `|k(τ)| ≤ |k(0)| + |k(3)| + 6 + 2√τ` (`abs_archKernel_le`).
- `tendsto_poleMoment_dil`, `tendsto_weilB_dil`: the pole moment and the cross form `B_x(g(·/λ), h)` converge too
  (`RH.Thesis.Golden.cosTransform_dilate`).
- `exists_photon_window`: a window of level 2 with nonzero pole moment (a symmetric bump).
- **`posAt_critical`**: positivity on `[n, y*)` and at `n` gives positivity at `y*` (dilate to `y*^λ < y*`, correct the pole
  moment with the photon-carrying window, let `λ → 1`).
- **`critical_level_closed`**: if RH fails, `W_n ≥ 0` on photon-free windows of every level in `[n, y*]` and fails at every
  level `> y*`.

- **`inf_zero_critical`** / **`critical_level_no_gap`**: if RH fails, at the critical level the infimum of `W_n(h)/∫ h²` over
  photon-free windows of level `y*` is `0` (for every `c₀ > 0` some `h` has `W_n(h) < c₀ ∫ h²`). Proof by contradiction: a
  gap `c₀` at `y*` is pushed up to level `y*^{1/λ}` by dilating a normalised failing window `g` there down to `y*` and
  correcting its pole moment with the photon window (`gap_transfer`). The estimates are uniform over normalised
  photon-free `g` with `W_n(g) < 0`, because then `E(g) = (1/π)∫ĝ²(k − k(0)) ≤ 2S(n) − k(0)` (`excessEnergy_le`):
  - `kernel_modulus`: `k(σ/λ) − k(σ) ≤ ε` for all `σ ≥ 0`, uniformly as `λ → 1⁻` (sealed
    `RH.Plans.DigammaFix.ArchLogSharp.abs_archKernel_sub_log_le`, `|k(τ) − log(τ/2π)| ≤ 17/τ` for `τ ≥ 3`; uniform
    continuity of `k` on a compact below);
  - `abs_autocorr_sub_le_gap`: `|A_g(v) − A_g(u)| ≤ T|v − u| ∫ g² + 2E(g)/(k(T) − k(0))` (sealed Wiener–Khinchin
    `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real` and Plancherel `RH.Thesis.CC.plancherel_window`; `k(T) − k(0)` is
    made large by the sealed `RH.Bet.archKernel_ge_log`);
  - `abs_poleMoment_dil_le`: `|M₀(g(·/λ))| ≤ e^{log y/4}(1 − λ)(log y/2) ∫|g|` for photon-free `g`;
  - `dil_weilForm_le`, `arch_dil_le`, `abs_combAt_sub_le`: the dilated form against `λ W_n(g)`;
  - `abs_weilB_le`, `integral_abs_window_le` (`∫|g| ≤ (∫g² + log y)/2`), `weilForm_smul`, `exists_normalised_bad`.

69 theorems in the file now; every headline `#print axioms` `[propext, Classical.choice, Quot.sound]`.

## Part B, a null vector at the critical level (attainment, in the closure)

- **`null_vector_critical`**: if RH fails there are `n ≥ 2`, the critical level `y* ∈ [n, n + 1]` (with `W_n ≥ 0` on
  photon-free windows of every level in `[n, y*]` and failing above), and an even `g* ∈ L²`, vanishing outside
  `[−log y*/2, log y*/2]`, with `∫ g*² = 1`, `M₀(g*) = 0`, `ĝ*² k` integrable on `(0, ∞)` and `W_n(g*) = 0`; `g*` is the
  `L²` limit of photon-free windows `f_j` of level `y*` with `W_n(f_j) → 0`. The integrability clauses make every term of
  `W_n(g*)` a genuine integral (`g* ∈ L²` with compact support, so `g* e^{−w/2}`, `g* cos(τ·)`, `g*(w) g*(w + u)` are
  integrable; `ĝ*² k` is stated).
- The route, as planned, with one simplification:
  - `exists_minimising`: normalised photon-free `g_k` of level `y*`, `0 ≤ W_n(g_k) < 1/(k + 1)` (from `inf_zero_critical`
    and `PosAt n y*`).
  - Compactness: `|ĝ_k| ≤ (1 + log y*)/2` and `ĝ_k` equi-Lipschitz (`abs_cosTransform_sub_le`); Tychonoff on `ℚ → ℝ`
    (first countable) gives a subsequence converging at every rational (`exists_subseq_rat`), hence uniformly Cauchy on
    every `[0, T]` (`uniform_cauchy_of_rat`).
  - `l2_cauchy`: Cauchy in `L²` by Plancherel on the differences, the tails beyond `T` controlled by the energy bound
    `E(g_k) ≤ 1 + 2S(n) − k(0)` through `k(T) − k(0)` large.
  - `exists_l2_limit`: completeness of `L²` (Mathlib's `Lp`); the limit symmetrised and cut to `[−log y*/2, log y*/2]`
    without losing the convergence.
  - Pairings converge by Cauchy–Schwarz (`abs_integral_mul_le_sqrt`, from the `L²` inner product): the pole moment, the
    transforms at every `τ`, the autocorrelations at every shift, `∫ g*² = 1`.
  - **The simplification**: instead of re-proving `W_n ≥ 0` on the closure by approximation, the parallelogram law at the
    positive level `y*` (`energy_diff_le`: `W(a − b) ≤ 2W(a) + 2W(b)` because `W(a + b) ≥ 0`) makes the minimising
    sequence Cauchy in the energy norm too (`spec_cauchy`, weight `1 + k − k(0)`). Fatou (`fatou_real`, from Mathlib's
    `lintegral_liminf_le`) then puts the limit transform in the weighted space, and `∫₀^∞ ĝ_j² k → ∫₀^∞ ĝ*² k`
    (`tendsto_arch_of_spectral`); so `W_n(f_j) → W_n(g*)` exactly, and `W_n(g*) = 0`.


## The Euler–Lagrange equation for the null vector (Tom: "Yes, prove it")

- **`null_vector_euler_lagrange`**: the statement of `null_vector_critical`, plus: for every photon-free window `h` of
  level `y*`, `ĝ* ĥ k` is integrable on `(0, ∞)` and `B_n(g*, h) = 0`.
- Proof: `B_n(f_j, h) → B_n(g*, h)` term by term (`tendsto_weilB_of_l2`): the pole moments; the archimedean cross term by
  `|b c k| ≤ C_k (t b² + c²/t)(1 + k − k(0))/2` and the weighted convergence of the transforms (`tendsto_arch_cross`); the
  cross-correlations `C_{f_j,h}(u)`, `C_{h,f_j}(u)` as `L²` pairings against `h(· + u)`, `h(· − u)` (`cross_swap`). Then
  `0 ≤ W_n(f_j + c h) = W_n(f_j) + 2c B_n(f_j, h) + c² W_n(h)` (positivity at `y*`, `weilForm_add`) passes to
  `0 ≤ 2c B_n(g*, h) + c² W_n(h)` for every `c`, so `B_n(g*, h) = 0` (`eq_zero_of_quad_nonneg`).

113 theorems in the file now; every headline `#print axioms` `[propext, Classical.choice, Quot.sound]`.

## Not proved (the next steps, in order)

1. **The minimiser is simple and even**: `g*` is even by construction; simplicity is the thesis's pinning lemma
   (`thesis_gaps/PinningLemma.lean`, compiled at the pin) under its budget `(1 + ρ)^4 < K`.
2. **A simple even null vector has a transform with only real zeros, and the failure forces an off-line zero into it.**
   This is the content; nothing in the DAG or the thesis supplies it. `g*` is not known to be smooth (the archimedean
   symbol grows like `log τ`, so no regularity is expected from the Euler–Lagrange equation).
