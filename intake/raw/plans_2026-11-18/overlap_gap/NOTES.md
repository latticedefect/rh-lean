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

## Quick test: the cut kernel's energy against the gap (`scratch/cut_energy.py`, `scratch/cut_energy.out`)

Tom 2026-11-18: "Yes, run it". `ζ`, the door's full even form `F = M + 2ccᵀ` (`door_ground_states`, rung 1) on the first
`J` even Legendre modes of the window, levels 2 to 24, at (dps, J) = (70, 64), (70, 80), (100, 80). The cut is
`kernel_null_overlap`'s (the kernel of `ξ` tapered smoothly on the window's outer quarter), not the Lean `xiCut`. On the
basis's span `W(u) ≥ mu₀N + (mu₁ − mu₀)(N − (θ·u)²)` holds exactly, so the door's `hq` with `Δ = mu₁ − mu₀` holds there
iff `r = (R − mu₀)/(mu₁ − mu₀) < 1`, `R = W(u)/∫u²`. At levels 2 to 4 the eigenvalues reproduce `ladder.jsonl` (J = 64)
to all printed digits; `∫u²` on the basis equals `∫h²` to `10⁻¹¹`.

| level | `R` (cut kernel) | `mu₀` | `mu₁` | `r` | `1 − (θ·u)²/N` |
|---|---|---|---|---|---|
| 2 | `1.563·10⁻²` | `1.33·10⁻³` | `0.661` | `0.0217` | `0.0128` |
| 3 | `4.215·10⁻⁴` | `5.5·10⁻⁸` | `1.46·10⁻³` | `0.289` | `0.0127` |
| 4 | `1.946·10⁻⁵` | `7.5·10⁻¹³` | `1.54·10⁻⁷` | `126` | `0.0069` |
| 6 | `7.164·10⁻⁹` | `7.3·10⁻²³` | `1.28·10⁻¹⁶` | `5.6·10⁷` | `0.0027` |
| 8 | `1.652·10⁻¹¹` | `4.1·10⁻³³` | `2.1·10⁻²⁶` | `7.7·10¹⁴` | `0.0014` |
| 12 | `5.095·10⁻¹⁷` | `≤ 7.9·10⁻⁵⁴` | `≤ 1.9·10⁻⁴⁶` | `≥ 2.7·10²⁹` | `6.0·10⁻⁴` |
| 16 | `5.936·10⁻²²` | `≤ 2.3·10⁻⁶⁶` | `≤ 1.7·10⁻⁵⁹` | `≥ 3.5·10³⁷` | `2.0·10⁻⁴` |
| 24 | `3.330·10⁻³¹` | `≤ 6.8·10⁻⁸⁰` | `≤ 1.2·10⁻⁷²` | `≥ 2.7·10⁴¹` | `2.4·10⁻⁵` |

- `R` agrees between J = 64 and J = 80 to `10⁻⁶` relative up to level 8 and to 0.4 % at level 24, and between dps 70 and
  100 at J = 80.
- `mu₀`, `mu₁` agree between J = 64 and 80 to 3 % up to level 8; from level 12 they do not (J = 64 gives `3.3·10⁻⁵⁰`,
  `6.3·10⁻⁴⁵` at 12), and at level 24 dps 70 is too low (its row has `mu₀ ≈ mu₁ ≈ 10⁻⁷⁰`; the table uses dps 100). The
  basis values are upper bounds on the true ones (Rayleigh–Ritz), and `R` is converged, so `r` there is a lower bound.
- So the gap door fails for `ζ` from level 4 by a factor that grows with the level, even with `Δ` allowed to depend on
  the level: the cut kernel's energy is orders above the gap. Its overlap with the basis's ground state is at least
  0.987 of its norm at every level (last column; from level 12 not converged in J). The energy is carried by the higher
  states, at weight small enough not to spoil the overlap; a bound by energy alone cannot see that, since it gives the
  weight on the second state only as `(R − mu₀)/(mu₁ − mu₀)`. An overlap proof for `ζ` has to bound the projection on
  the second state some other way.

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
  `Δ (∫Φ_k² − δ²)`. Of RH's strength (with the overlap it gives RH). For `ζ` both halves fail on the computed levels: the
  gap falls with the level, and the cut kernel's energy exceeds it from level 4 (quick test above).
- Not sealed.
