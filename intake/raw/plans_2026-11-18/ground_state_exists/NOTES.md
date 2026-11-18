# Ground states of the level forms exist (reduced to one compactness statement)

Tom 2026-11-18: "how do we close it", "the new stuff we've added should", "Yes, start" (on proving that ground states exist,
the input `hgs` of the sealed null-window doors `riemannHypothesis_of_cut_overlap`, `_kernel_overlap`, `_nearNull_overlap`).

`GroundStateExists.lean`, compiled with `lake env lean` against the sealed modules it imports (`GroundStateExists.out`: no
errors, no warnings; the three main statements on `[propext, Classical.choice, Quot.sound]`). Namespace `RH.GroundExists`.

## Why it is on the path

The one open statement the root reaches is `RH.Stitch.TransferStep.widen_core_ge_three`. The sealed
`riemannHypothesis_of_cut_overlap` (Nov 17) composed with the sealed `widen_core_iff_riemannHypothesis` gives its exact
statement (checked in Lean, standard axioms), from two inputs: ground states `θ k` at levels `x k → ∞`
(`IsGroundState (x k) (m k) (θ k)`), and `δ ≤ |∫ θ_k Φ_X|`, `X = (log x k)/2 − 1`. The second is of RH's strength. Nothing in
the record proved the first. This folder reduces it to one statement that is not of RH's strength.

## Statements

| statement | what it says |
|---|---|
| `crudeBottom`, `lowerAt_crude` | `LowerAt x (k(0) − 2 Σ_{n≤x} Λ(n) n^{−1/2})` at every level: `k ≥ k(0)` on `(0, ∞)` (`archKernel_mono'`), Plancherel (`plancherel_window`), pole part a square, `|A_g| ≤ ∫ g²` (`abs_autocorr_le`) |
| `bottom`, `bddBelow_values`, `lowerAt_bottom` | `bottom x` = inf of `W_x` over unit windows of level `x`; it is a lower bound at level `x` (scaling, `weilForm_smul`) |
| `sq_le_of_quadratic`, **`variational_sq`** | for a lower bound `m`, a unit window `g` and a window `h`: `(B_x(g,h) − m ∫gh)² ≤ (W_x(g) − m)(W_x(h) − m ∫h²)` (`weilForm_lin2`, `weilBilin_comm`) |
| `integrable_of_memLp_support`, `tendsto_integral_mul`, `abs_cosTransform_sub_le`, `abs_cosTransform_le`, `continuous_cosTransform`, `integrableOn_arch_pair`, `tendsto_arch_pair`, `tendsto_crossAutocorr`, `tendsto_poleMoment`, **`tendsto_weilB`** | `B_x(·, h)` for a fixed window `h` is continuous for `L¹` convergence of functions vanishing outside the window (each part moves by a constant times `∫ |g − θ|`) |
| **`groundState_of_tendsto`** | unit windows `g j` of level `x` with `W_x(g j) → bottom x`, converging in `L¹` to an even `θ ∈ L²` vanishing outside the window with `∫ θ² = 1`: `θ` is a ground state at level `x` with bottom `bottom x` (no lower semicontinuity needed: `variational_sq` along the sequence) |
| `exists_unit_window`, `exists_minimizing` | at every level `x > 1` a unit window (`exists_window_pole_pos`) and a minimizing sequence |
| `MinimizingCompact` | every minimizing sequence of unit windows has a subsequence converging in `L¹` to such a `θ` (stated, not proved) |
| **`groundState_exists`** | `1 < x`, `MinimizingCompact x`: some `θ` is a ground state at level `x` with bottom `bottom x` |
| **`riemannHypothesis_of_compact_cut_overlap`** (door) | levels `x k > 1` tending to infinity with `MinimizingCompact (x k)`, and `δ > 0` with `δ ≤ |∫ θ Φ_X|` for every ground state `θ` at the bottom of each level: Mathlib's RH (the sealed `riemannHypothesis_of_cut_overlap`) |

## What remains

- `MinimizingCompact x` at a sequence of levels. Not of RH's strength. The argument (by hand, not in Lean): along a
  minimizing sequence `∫₀^∞ ĝ_j² (k − k(0))` is bounded (pole part `≥ 0`, prime part `≤ Σ Λ(n) n^{−1/2}`), and
  `k(τ) ≥ −5.39 + ½ log(τ/2)` (`RH.Bet.archKernel_ge_log`), so the transforms' tails beyond `R` are uniformly small. On
  `[0, R]` the transforms are uniformly bounded (`≤ √(log x)`) and uniformly Lipschitz (the window is bounded), so a
  subsequence converges at every point (countable dense set, then equicontinuity). With Plancherel for the differences
  (windows) the subsequence is Cauchy in `L²`; its limit, made even and cut to the window on a null set, is the `θ`
  (`L¹` convergence on the bounded window by Cauchy–Schwarz).
- The overlap `δ ≤ |∫ θ_k Φ_X|`: of RH's strength (`dag/STATE.md` row 83).
