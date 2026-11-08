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

## Not proved (the next steps, in order)

1. **The infimum at `y*` is attained (a null window).** The infimum is now `0` (`inf_zero_critical`); a minimising
   sequence of normalised photon-free windows of level `y*` has `W_n → 0`, hence bounded energy, hence (Arzelà–Ascoli on
   the transforms, uniform `L²` tails from the energy, Plancherel) a Cauchy subsequence in `L²`. The limit is not smooth in
   general: the null vector lives in the closure of the windows, where `W_n ≥ 0` must be re-proved by approximation
   (dilate below `y*`, mollify, correct the pole moment) and `W_n(limit) ≤ liminf` by Fatou on `ĝ²(k − k(0))`.
2. **The minimiser is simple and even**: the thesis's pinning lemma (`thesis_gaps/PinningLemma.lean`, compiled at the pin)
   under its budget `(1 + ρ)^4 < K`.
3. **A simple even null window has a transform with only real zeros, and the failure forces an off-line zero into it.**
   This is the content; nothing in the DAG or the thesis supplies it.
