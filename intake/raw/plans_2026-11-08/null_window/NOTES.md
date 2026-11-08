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

## Route 1 against the live path (Tom: "Yes, do both")

- `critical_level_of`, **`null_vector_of_failure`**: the whole construction per `n`. If `W_n ≥ 0` on photon-free windows of
  level `n` (`PFLevel n`) and fails on one of level `n + 1` (the negation of the live path's open
  `RH.Stitch.TransferStep.widen_core` at `n`), there are a critical level `y* ∈ [n, n + 1]` and a null vector of `W_n` at `y*`
  (`IsNullVector`: even, `L²`, vanishing outside `[−log y*/2, log y*/2]`, `∫ g*² = 1`, `M₀(g*) = 0`, `ĝ*² k` integrable,
  `W_n(g*) = 0`, and the weak Euler–Lagrange equation with its cross-term integrability).
- **`widen_core_of_no_null_vector`**: `widen_core`'s statement at `n`, from `PFLevel n` and the absence of a null vector at
  every critical level `y* ∈ [n, n + 1]` (positive at `y*`, failing above).
- **`riemannHypothesis_of_no_null_vector`**: RH from that absence for every `n ≥ 2`, through the sealed door
  `RH.Stitch.riemannHypothesis_of_widen_core`; standard axioms. This is route 1's door; its one hypothesis is the
  non-existence of the critical null vector.
- Assessment (not in Lean): the hypothesis is a reformulation of `widen_core`, not a weakening. Under RH the explicit formula
  writes `W` as a sum over the zeros that is strictly positive on nonzero functions of finite energy, so no null vector
  exists; the reduction only says where a failure would have to show itself.
- `null_vector_euler_lagrange` is now the composite of `first_failure` and `null_vector_of_failure`; `critical_level` of
  `first_failure` and `critical_level_of`.

117 theorems in the file now; every headline `#print axioms` `[propext, Classical.choice, Quot.sound]`.

## When this moves from intake (Tom 2026-11-08: "lets make a note to do that when me move from intake")

Seal route 1 as a door in the DAG, so that `dag/ROUTES.md` shows it as a second route next to
`RH.Stitch.riemannHypothesis_of_widen_core`: freeze `riemannHypothesis_of_no_null_vector` with `IsNullVector`, `PosAt` and
the statements it uses (`widen_core_of_no_null_vector`, `null_vector_of_failure` and their lemmas), through the unit process
(stage, fast check, freeze, full build, axioms, record, checks, commit and tag). Its one hypothesis, the non-existence of the
critical null vector, is then the route's open statement.

## Not proved (the next steps, in order)

1. **Real zeros of `ĝ*`.** Correction of the earlier note here, which said nothing in the DAG supplies this: the sealed
   `RH.ConnesVS.theorem_6_1` (Connes–van Suijlekom, Thm. 6.1) is the statement for forms whose matrix in the basis
   `e^{2πikt}` of `L²[0, 1]` has the shape `SpecialQ q a b` (`q_nn = a_n`, `q_mn = (b_m − b_n)/(m − n)`, `a` even, `b`
   odd). Its hypotheses: a lower bound `λ` on every truncation (H1); a gap `λ + δ` off the ground state `ξ` (H2); even
   truncations approximating `ξ` with Rayleigh quotient `< λ + ε` (H3); `ξ` even; its transform `ftl2 ξ` nonzero somewhere
   in the upper half-plane. Then every zero of `ftl2 ξ` is real. Bridges from `g*` (status from the "Quadratic forms
   formalization" session's message of 2026-11-08, intake `intake/raw/plans_2026-11-08/connes_quadratic/`, commits a9cf8a5d,
   e071fffe, 41102eea, its NOTES.md §§4–5; standard axioms, not in the DAG):
   - (a) **the form: built.** `Prop41.lean` `specialQ_qWeil (hx : 1 < x)` gives the sealed `SpecialQ` for the matrix of the
     whole Weil kernel at `L = log x` in the basis `U_n` on `[0, L]` (archimedean finite part with the Lévy weight, the pole
     density `2 cosh(y/2)`, the prime comb); `ArchLevy.lean` `weilForm_eq_pairing_convStar` identifies `weilForm x g` on
     windows with that pairing. `SpecialQ` is scale free, so no `[0, 1]` rescaling is needed.
   - (b) **H1: proved for the unconstrained form, and this changes the bridge.** `Prop41.lean` `H1_weil` is H1 at
     `λ* = lamStar x`, the infimum of the Rayleigh quotients over all trigonometric polynomials on `[0, L]`: no photon
     constraint, no evenness, odd functions included. So `theorem_6_1` (`theorem_6_1_weil`, with `hq` and H1 discharged) is
     about the global ground state of the unconstrained form. `g*`, a minimiser over photon-free even windows, qualifies only
     if it is that global ground state (constraints inactive, `λ* = 0` at the critical level); compressing to the
     photon-free hyperplane breaks the `SpecialQ` shape. That is what bridge (b) now has to show.
   - (c) **the gap** `δ` of H2: untouched. Simplicity and isolation of the bottom of the spectrum, the thesis's pinning lemma
     (`thesis_gaps/PinningLemma.lean`, compiled at the pin) under its budget `(1 + ρ)^4 < K`; `g*` is even.
   - (d) **H3 and the transform**: untouched, except `hU`, which `Gaps.lean` `ne_zero_of_H3` / `hU_of_ne_zero` remove. Caveat:
     the sealed `RH.ConnesVS.hk (2πm) k = 0` for every `k`, so `ftl2 ξ (2πm) = 0` for every `ξ`; these extra zeros are real,
     so no conclusion is wrong, but `ftl2` is not the paper's `ξ̂` on `2πℤ` (`Gaps.lean` `ftOn01_eq_ftl2` holds off `2πℤ`;
     `theorem_6_1_L2` states the theorem in function form).
   Still open after `theorem_6_1_weil`: `δ > 0`, `ξ ∈ ℓ²`, H2 and H3 at `lamStar x`, `ξ` even.
2. **The contradiction: the failure forces an off-line zero into `ĝ*`.** Nothing in the DAG or the thesis supplies it; this
   is the content of RH. `g*` is not known to be smooth (the archimedean symbol grows like `log τ`, so no regularity is
   expected from the Euler–Lagrange equation).
