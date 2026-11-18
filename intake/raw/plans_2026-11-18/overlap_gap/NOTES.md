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
- On the basis, with this cut (not the Lean `xiCut`), `r > 1` from level 4. These are finite-basis numbers for a
  different cut; no statement about the form or the door's `hq` is drawn from them.

## Quick test: the gap above the lowest `k` states (`scratch/cluster_gap.py`, `.out`, `.table`)

Tom 2026-11-18: "what if the forth order is degenerate". Same form, basis and cut, all 80 (and 64) eigenpairs at dps
100; `w_j` the cut's weight on state `j`, `r_k = (R − mu₀)/(mu_k − mu₀)`. If the lowest `k` states were one eigenspace
at the bottom, the door could take the cut's normalised projection on it as its ground state, and the gap bound would
give the cut's weight in it as at least `1 − r_k`.

| level | smallest `k` with `r_k < 1` (J = 80; J = 64) | `r_k` | `mu_{k−1}` | `R` | `mu_k` | weight outside the `k` states |
|---|---|---|---|---|---|---|
| 2 | 1; 1 | 0.022 | `1.3·10⁻³` | `1.6·10⁻²` | 0.66 | 0.013 |
| 3 | 1; 1 | 0.29 | `5.5·10⁻⁸` | `4.2·10⁻⁴` | `1.5·10⁻³` | 0.013 |
| 4 | 2; 2 | 0.0076 | `1.5·10⁻⁷` | `1.9·10⁻⁵` | `2.6·10⁻³` | `4.0·10⁻⁵` |
| 6 | 3; 3 | 0.011 | `2.3·10⁻¹¹` | `7.2·10⁻⁹` | `6.3·10⁻⁷` | `5.3·10⁻⁸` |
| 8 | 4; 4 | 0.11 | `3.4·10⁻¹⁵` | `1.7·10⁻¹¹` | `1.4·10⁻¹⁰` | `3.5·10⁻¹¹` |
| 12 | 7; 7 | `4·10⁻⁴` | `4.8·10⁻¹⁸` | `5.1·10⁻¹⁷` | `1.3·10⁻¹³` | `2.5·10⁻¹⁷` |
| 16 | 9; 8 | `1.5·10⁻³` | `2.5·10⁻²³` | `5.9·10⁻²²` | `4.1·10⁻¹⁹` | `2.2·10⁻²²` |
| 24 | 10; 9 | 0.34 | `2.0·10⁻³⁴` | `3.3·10⁻³¹` | `9.8·10⁻³¹` | `3.1·10⁻³¹` |

- On the basis, with the tapered cut: at level 8, `mu₀ … mu₃ = 4·10⁻³³, 2·10⁻²⁶, 2·10⁻²⁰, 3·10⁻¹⁵`, the cut's energy
  per norm `1.7·10⁻¹¹`, `mu₄ = 1.4·10⁻¹⁰`, `r₄ = 0.11`. From level 12 the basis's eigenvalues are not converged
  (J = 64 and 80 differ). `Σ_j w_j = 1` and `Σ_j mu_j w_j = R` to 12 digits at every level. No statement about the
  form is drawn from these numbers.
- In Lean: `riemannHypothesis_of_cut_overlap` and `riemannHypothesis_of_nearNull_overlap` take one chosen ground state
  per level, so an exactly degenerate bottom costs nothing (choose the cut's projection on the eigenspace).
  `riemannHypothesis_of_gap` here asks `GapForm` of every ground state, which a degenerate bottom violates. For the
  real, non-degenerate cluster the projection is not an eigenvector. The doors use the eigen-equation only through
  `groundState_pairing` (`m ∫θh = B_∞(h, θ)`, giving `|m| δ ≤ |B_∞(h, θ)|`). An eigen-equation that holds up to the
  cluster's width `η_k` gives `|m| δ ≤ |B_∞(h, ψ)| + η_k ‖h‖` by the same argument: `ApproxGround.lean` below.

## The door with approximate ground states (`ApproxGround.lean`)

Tom 2026-11-18: "Yes, write it". Compiled with `lake env lean` against the sealed modules it imports
(`ApproxGround.out`: no errors, no warnings; all ten statements on `[propext, Classical.choice, Quot.sound]`).
Namespace `RH.OverlapGap`.

| statement | what it says |
|---|---|
| `IsApproxGround x m η ψ` | `m` a lower bound of the form at level `x`; `ψ` even, `L²`, in the window, `∫ψ² = 1`, and `|B_x(ψ, h) − m∫ψh| ≤ η (∫h²)^{1/2}` for every window `h` of level `x` |
| `isApproxGround_of_isGroundState` | a ground state is an approximate ground state of width 0 |
| `approxGround_pairing` | for a window `h` of level `1 < y ≤ x`: `|m∫ψh − B_∞(h, ψ)| ≤ η (∫h²)^{1/2}` (the sealed `groundState_pairing` up to the width) |
| `riemannHypothesis_of_approx_overlap` (door) | widths `η_k → 0`, windows `h_k` with `∫h_k² ≤ B`, `B_∞(h_k, ψ_k) → 0`, overlap `≥ δ`: RH (onto the sealed `riemannHypothesis_of_lowerAt_tendsto`) |
| `riemannHypothesis_of_approx_nearNull_overlap` (door) | the same with `NearNull (x_k) (ε_k) (h_k)`, `ε_k → 0` |
| `abs_mol_normed_xiCut_le`, `integral_sq_mol_xiCut_le` | for a normalised bump of radius `≤ 1`, `|ρ ⋆ Φ_X| ≤ C₀e³e^{−3|w|}` at every cut, so `∫(ρ ⋆ Φ_X)²` is bounded by one constant |
| `riemannHypothesis_of_approx_kernel_overlap` (door) | the sealed `riemannHypothesis_of_kernel_overlap` with approximate ground states, for a normalised bump (uses the sealed `nearNull_mol_xiCut`) |
| `riemannHypothesis_of_approx_cut_overlap` (door) | the sealed `riemannHypothesis_of_cut_overlap` with approximate ground states: widths `η_k → 0` and `|∫ψ_k Φ_X| ≥ δ`, `X = (log x_k)/2 − 1`, give RH (same proof, mollifying inside) |
| **`riemannHypothesis_of_approx_ground_overlap`** (door) | at each level some approximate ground state at the bottom (`RH.GroundExists.bottom`) of width `η_k → 0` with `|∫ψ Φ_X| ≥ δ`: RH. The exact door `riemannHypothesis_of_ground_overlap` asks the overlap of every exact ground state; this one asks it of one vector |
| `widen_core_ge_three_of_approx_ground_overlap` | the statement of the live path's open `widen_core_ge_three` from the same hypotheses (`widen_core_iff_riemannHypothesis`) |

- Why the width works: in a spectral picture, a unit `ψ` in the span of states with eigenvalues in `[m, m + η]` has
  `|B(ψ, h) − m⟨ψ, h⟩| ≤ η‖h‖`. With `ψ` the cut's normalised projection on the lowest `k` states, the quick test above
  measures the inputs on the basis: width `mu_{k−1} − mu₀`, below the cut's energy (`3.4·10⁻¹⁵` at level 8,
  `2.5·10⁻²³` at 16), and the cut's weight in the `k` states, all but `3.5·10⁻¹¹` at level 8.
- Open input: at levels tending to infinity, a unit vector within `η_k → 0` of the bottom (in the sense of
  `IsApproxGround`) whose overlap with the cut kernel stays above `δ`. Of RH's strength (the door gives RH). The cut
  of the quick tests is tapered on the outer quarter; the doors' `xiCut` is not.
- Not sealed. The doors apply sealed results (`riemannHypothesis_of_lowerAt_tendsto`, `nearNull_mol_xiCut`,
  `abs_overlap_sub_le`, `exists_bump_close`, `widen_core_iff_riemannHypothesis`); nothing sealed applies them.

## The cut, and the door with the kernel uncut (`KernelOverlap.lean`)

Tom 2026-11-18: "well did you want to fix xicut?", "it doesn't have to use smooth it might be a mistake", "don't make
fuckign assumption based on margin/error numbers". The quick tests above used `kernel_null_overlap`'s cut (the kernel
tapered on the window's outer quarter), not the Lean `xiCut`, which is the kernel times
`smoothTransition(((X+1)² − u²)/((X+1)² − X²))` with `X = (log x)/2 − 1`: equal to the kernel on `|w| ≤ a − 1` and 0 at
`|w| = a`. A ground state vanishes outside its window, so the kernel cut sharply at the window's edge pairs with it as
the kernel itself does, `∫θΦ`; the doors mollify the cut inside their proofs, so the input needs no smooth cut.

`KernelOverlap.lean`, compiled with `lake env lean` (`KernelOverlap.out`: no errors, no warnings; four statements on
`[propext, Classical.choice, Quot.sound]`):

- `abs_overlap_kernel_sub_cut_le`: for a unit `L²` `θ` in `[−a, a]` and `X ≥ 0`,
  `|∫θΦ − ∫θ xiCut X| ≤ (a + ½) C₀ e^{−3X}` (the sealed `abs_xiTail_le_exp`, `integral_abs_le_of_unit`).
- **`riemannHypothesis_of_xiKernel_overlap`** (door): ground states at levels `→ ∞` with `|∫θ_kΦ| ≥ δ` give RH (from
  some level on the overlap with `xiCut((log x_k)/2 − 1)` is at least `δ/2`; the sealed `riemannHypothesis_of_cut_overlap`).
- `riemannHypothesis_of_ground_xiKernel_overlap` (at the bottom, ground states from `groundState_exists_of_one_lt`) and
  `widen_core_ge_three_of_ground_xiKernel_overlap` (the open statement's form).

Quick test (`scratch/xicut_overlap.py`, `xicut_overlap.out`; `CUT=sharp`, `sharp_overlap.out`): `ζ`, the basis of the
tests above, J = 64 and 80, dps 100. Numbers as measured, with the basis's ground vector `θ₀`; no bound is drawn from
them. The overlaps are tabulated in `STITCH.md`. The cut's energy per norm `R`:

| level | `R`, Lean `xiCut` (J = 80; 64) | `R`, kernel on the whole window (J = 80; 64) |
|---|---|---|
| 2 | | `2.571·10⁻²`; same |
| 3 | | `2.786·10⁻⁴`; same |
| 4 | | `1.721·10⁻⁶`; same |
| 8 | `1.154·10⁻⁷`; same | `3.489·10⁻¹⁶`; same |
| 10 | `1.476·10⁻⁷`; same | |
| 12 | `4.454·10⁻⁸`; same | `2.079·10⁻²⁶`; same |
| 16 | `4.503·10⁻¹⁰`; same | `7.717·10⁻³⁷`; same |
| 20 | `2.697·10⁻¹²`; same | |
| 24 | `9.997·10⁻¹⁴`; same | `5.5·10⁻⁵⁸`; `3.3·10⁻⁴⁷` (not converged) |

## The dropped proofs (read, not used)

- `~/Developer/new-physics/ym_gap` (the YM repository) and its `OAI` drop, the OpenAI Wilson Yang–Mills source
  distribution; `~/Developer/new-physics/openai-math` (`ClassicalON`: exponential decay for the 2D O(n) model; the
  combinatorics there, `gap_transfer`, is PCP gap amplification). `ym_gap/SCOUT_2026-11-18.md` maps them against the YM
  Lean. Nothing in them proves a spectral gap for this form. The YM project's own open inputs are of the shape of
  `GapForm`: a gap above a ground state, uniform in the scale (`ReferenceGapAbove`, `FamilySliceGapInput`).
- `intake/raw/plans_2026-11-17/ym_gap_newer/` here (with its `OAI/` copy): the half-step and ladder files; none states a
  gap for the level form.

## What remains

- One of the four `[OPEN …]` inputs of `STITCH.md`, for one sequence of levels tending to infinity; the most direct is
  `[OPEN OVERLAP-Φ]`: every ground state at the bottom keeps `|∫θΦ| ≥ δ` with the kernel itself (no cut). Each is of
  RH's strength (its door gives RH).
- Not sealed.
