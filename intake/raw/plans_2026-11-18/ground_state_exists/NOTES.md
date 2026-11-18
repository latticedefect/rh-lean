# Ground states of the level forms exist

Tom 2026-11-18: "how do we close it", "the new stuff we've added should", "Yes, start" (on proving that ground states exist,
the input `hgs` of the sealed null-window doors `riemannHypothesis_of_cut_overlap`, `_kernel_overlap`, `_nearNull_overlap`),
"Yes, prove it" (the compactness of minimizing sequences).

`GroundStateExists.lean`, compiled with `lake env lean` against the sealed modules it imports (`GroundStateExists.out`: no
errors, no warnings, no `sorry`; 44 theorems; the seven printed statements on `[propext, Classical.choice, Quot.sound]`).
Namespace `RH.GroundExists`.

## Why it is on the path

The one open statement the root reaches is `RH.Stitch.TransferStep.widen_core_ge_three`. The sealed
`riemannHypothesis_of_cut_overlap` (Nov 17) composed with the sealed `widen_core_iff_riemannHypothesis` gives its exact
statement (checked in Lean, standard axioms), from two inputs: ground states `θ k` at levels `x k → ∞`
(`IsGroundState (x k) (m k) (θ k)`), and `δ ≤ |∫ θ_k Φ_X|`, `X = (log x k)/2 − 1`. The second is of RH's strength. Nothing in
the record proved the first. This folder proves it at every level `x > 1`, so the open statement follows from the overlap
alone (`widen_core_ge_three_of_ground_overlap`).

## Statements

| statement | what it says |
|---|---|
| `crudeBottom`, `lowerAt_crude` | `LowerAt x (k(0) − 2 Σ_{n≤x} Λ(n) n^{−1/2})` at every level: `k ≥ k(0)` on `(0, ∞)` (`archKernel_mono'`), Plancherel (`plancherel_window`), pole part a square, `|A_g| ≤ ∫ g²` (`abs_autocorr_le`) |
| `bottom`, `bddBelow_values`, `lowerAt_bottom` | `bottom x` = inf of `W_x` over unit windows of level `x`; it is a lower bound at level `x` (scaling, `weilForm_smul`) |
| `sq_le_of_quadratic`, **`variational_sq`** | for a lower bound `m`, a unit window `g` and a window `h`: `(B_x(g,h) − m ∫gh)² ≤ (W_x(g) − m)(W_x(h) − m ∫h²)` (`weilForm_lin2`, `weilBilin_comm`) |
| `integrable_of_memLp_support`, `tendsto_integral_mul`, `abs_cosTransform_sub_le`, `abs_cosTransform_le`, `continuous_cosTransform`, `integrableOn_arch_pair`, `tendsto_arch_pair`, `tendsto_crossAutocorr`, `tendsto_poleMoment`, **`tendsto_weilB`** | `B_x(·, h)` for a fixed window `h` is continuous for `L¹` convergence of functions vanishing outside the window (each part moves by a constant times `∫ |g − θ|`) |
| **`groundState_of_tendsto`** | unit windows `g j` of level `x` with `W_x(g j) → bottom x`, converging in `L¹` to an even `θ ∈ L²` vanishing outside the window with `∫ θ² = 1`: `θ` is a ground state at level `x` with bottom `bottom x` (no lower semicontinuity needed: `variational_sq` along the sequence) |
| `exists_unit_window`, `exists_minimizing` | at every level `x > 1` a unit window (`exists_window_pole_pos`) and a minimizing sequence |
| `MinimizingCompact` | every minimizing sequence of unit windows has a subsequence converging in `L¹` to such a `θ` |
| `integral_abs_le_of_support`, `abs_cosTransform_sub_cosTransform_le`, `primeComb_le`, `archEnergy`, `integrableOn_energy`, `archEnergy_le`, `tail_le` | on a window of level `x`: `∫|f| ≤ εa + ∫f²/(2ε)`; the transform is `a∫|g|`-Lipschitz; `E(g) = ∫₀^∞ ĝ²(k − k(0)) ≤ π(W_x(g) + 2Σ_{n≤x}Λ(n)n^{−1/2} − k(0))` on unit windows; `∫_R^∞ ĝ² ≤ E(g)/(k(R) − k(0))` |
| `sq_dist_toLp`, `sq_norm_toLp`, `sq_dist_toLp_Lp`, `exists_subseq_tendsto_grid`, `uniform_cauchy_of_grid`, `exists_archKernel_ge`, `cosTransform_sub`, `window_sub`, `l2_cauchy` | distances in Mathlib's `L²` as integrals of squares; a bounded sequence on `ℕ × ℕ` has a pointwise convergent subsequence; uniformly Lipschitz functions converging on the grid `i/(m+1)` are uniformly Cauchy on `[0, R]`; `k(R) → ∞` (`archKernel_ge_log`); bounded energies plus uniformly Cauchy transforms give Cauchy in `L²` (Plancherel for differences of windows) |
| **`minimizingCompact`** | `MinimizingCompact x` at every level `x > 1`: the subsequence's `L²` limit, made even and cut to the window, is the `θ` (`∫ θ² = 1` from the norms, `L¹` from `L²` on the bounded window) |
| **`groundState_exists`**, **`groundState_exists_of_one_lt`** | at every level `x > 1` some `θ` is a ground state at level `x` with bottom `bottom x` |
| **`riemannHypothesis_of_compact_cut_overlap`** (door) | levels `x k > 1` tending to infinity with `MinimizingCompact (x k)`, and `δ > 0` with `δ ≤ |∫ θ Φ_X|` for every ground state `θ` at the bottom of each level: Mathlib's RH (the sealed `riemannHypothesis_of_cut_overlap`) |
| **`riemannHypothesis_of_ground_overlap`** (door) | the same with compactness discharged: levels `x k > 1` tending to infinity and the overlap `δ ≤ |∫ θ Φ_X|`, nothing else |
| **`widen_core_ge_three_of_ground_overlap`** | from the same overlap, the statement of the live path's open `RH.Stitch.TransferStep.widen_core_ge_three` (the sealed `widen_core_iff_riemannHypothesis`) |

## What remains

- The overlap `δ ≤ |∫ θ_k Φ_X|`, `X = (log x_k)/2 − 1`, for the ground states at the bottom of levels `x_k → ∞`: of RH's
  strength (the ground states are not orthogonal to the kernel of `ξ`; `dag/STATE.md` row 83 has the measurements). It is
  the only input of `riemannHypothesis_of_ground_overlap` and of `widen_core_ge_three_of_ground_overlap`.
- Sealed whole (`Vendor/Whole/Nov18/GroundStateExists.lean`, Tom: "Yes, seal it"); the root does not use these doors.
