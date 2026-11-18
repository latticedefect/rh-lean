# The overlap from a spectral gap above the bottom

Tom 2026-11-18: "now attack the overlap and check out the new stuff please"; "I mean the proofs that have been droped in
this repo work and in ymrepo".

`OverlapGap.lean`, compiled with `lake env lean` against the sealed modules it imports (`OverlapGap.out`: no errors, no
warnings; both printed statements on `[propext, Classical.choice, Quot.sound]`). Namespace `RH.OverlapGap`.

## Why it is on the path

The root's one open statement, `widen_core_ge_three`, follows from the overlap alone
(`RH.GroundExists.widen_core_ge_three_of_ground_overlap`): the ground states at the bottom of levels `x_k → ∞` keep
`|∫ θ_k Φ_X| ≥ δ` with the cut kernel of `ξ`. This folder reduces the overlap to a spectral gap above the bottom.

## Statements

| statement | what it says |
|---|---|
| `GapForm x m Δ θ` | every window `u` of level `x` has `m ∫u² + Δ(∫u² − (∫θu)²) ≤ W_x(u)`: the form on the windows orthogonal to `θ` is at least `m + Δ` |
| `overlap_sq_of_gap` | under `GapForm x m Δ θ`, `Δ > 0`: `∫u² − (W_x(u) − m∫u²)/Δ ≤ (∫θu)²` for every window `u` of level `x` |
| `xiCut_window_of_level` | for `x ≥ e²`, the cut kernel at `X = (log x)/2 − 1` is a window of level `x` (the sealed `xiCut_isWindow`) |
| **`riemannHypothesis_of_gap`** (door) | levels `x_k ≥ e²` tending to infinity, `GapForm` at the bottom with one `Δ > 0` for every ground state there, and `δ² ≤ ∫Φ_k² − (W(Φ_k) − bottom ∫Φ_k²)/Δ`: Mathlib's RH (the sealed `riemannHypothesis_of_ground_overlap`) |

## Quick test (`scratch/gap_quick.py`, `scratch/gap_quick.out`; stored eigenvalues, nothing recomputed)

- `ζ`, door's form, levels 1.5 to 4 (`2026-11-12_door_ground_states`): the four lowest even eigenvalues all fall with the
  level, one after another (level 4: `7.6·10⁻¹³, 1.5·10⁻⁷, 2.6·10⁻³, 0.55`); the gap `mu₁ − mu₀` falls from `1.06` to
  `1.5·10⁻⁷` while the bottom falls faster (gap/bottom from 12 to `2·10⁵`). `ℚ(i)`, levels 2 to 20: the same, gap `9·10⁻⁹`
  at level 20, gap/bottom `3·10⁵`. These windows are narrow (`log 4 < 1.4`) against the first zero (14.13).
- `ζ_K`, `K = ℚ(√−5)`, levels 2 to 20 (`2026-11-17_edge_state_control`): the gap stays between 1.2 and 1.9 while the
  bottom falls from 2.08 to `4.5·10⁻³`. From the cut kernel's stored overlaps with the four lowest even states
  (`2026-11-17_kernel_null_overlap`), the cut kernel's energy above the bottom is at least 4 to 14 % of the gap. That is a
  lower bound: the weight above the fourth state (2 to 11 %) has unknown energy, so the door's `hq` is not tested.
- Not measured: the cut kernel's energy `W(Φ_X)` itself, at levels where the cut is nearly null (the defect falls below
  `10⁻⁵` only from level 8).

## The dropped proofs (read, not used)

- `~/Developer/new-physics/ym_gap` (the YM repository) and its `OAI` drop, the OpenAI Wilson Yang–Mills source
  distribution; `~/Developer/new-physics/openai-math` (`ClassicalON`: exponential decay for the 2D O(n) model; the
  combinatorics there, `gap_transfer`, is PCP gap amplification). `ym_gap/SCOUT_2026-11-18.md` maps them against the YM
  Lean. Nothing in them proves a spectral gap for this form. The YM project's own open inputs are of the shape of
  `GapForm`: a gap above a ground state, uniform in the scale (`ReferenceGapAbove`, `FamilySliceGapInput`).
- `intake/raw/plans_2026-11-17/ym_gap_newer/` here (with its `OAI/` copy): the half-step and ladder files; none states a
  gap for the level form.

## What remains

- `GapForm` at a sequence of levels with one `Δ > 0`, and the cut kernel's energy above the bottom at most
  `Δ (∫Φ_k² − δ²)`. Of RH's strength (with the overlap it gives RH).
- Not sealed.
