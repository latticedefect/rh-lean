# Stitch table: the overlap route to `widen_core_ge_three`

Every statement of this folder's Lean, and the sealed statements they apply, labelled by what it concludes. Search a
label (for example `[RH]`, `[OPEN`) to find every place it appears. "Stitches onto" is the statement its proof applies,
read from the Lean. Status comes from Lean only: "sealed" means under `Vendor/Whole/`; "intake" means compiled here with
`lake env lean` (the `.out` files print the axioms) and not sealed.

## Labels

| label | the statement concludes |
|---|---|
| `[RH]` | Mathlib's `RiemannHypothesis` |
| `[WIDEN≥3]` | the statement of `RH.Stitch.TransferStep.widen_core_ge_three`: for `n ≥ 3` with `PFLevel n`, `0 ≤ W_n(g)` for every pole-free window `g` of level `n + 1` |
| `[EQUIV]` | an equivalence with RH |
| `[GROUND]` | a ground state exists, or is a special case of a wider notion |
| `[LOWER]` | a lower bound of the level's form |
| `[OVERLAP]` | a lower bound on an overlap `\|∫ θ h\|` or `(∫ θ u)²` |
| `[PAIRING]` | the identity `m ∫ θ h = B_∞(h, θ)`, exact or up to an error |
| `[BOUND]` | an inequality between kernels, cuts or integrals that a door uses |
| `[WINDOW]` | a function is a window of a level |
| `[DEF]` | a definition |
| `[OPEN …]` | an input no statement in the record proves |

## The open statement and the sealed chain it closes through

| statement | label | needs | stitches onto | status |
|---|---|---|---|---|
| `RH.Stitch.TransferStep.widen_core_ge_three` | `[WIDEN≥3]` | (its proof: `sorry`) | | **open**, the root's one `sorryAx` |
| `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis` | `[EQUIV]` | | | sealed |
| `RH.GroundExists.bottom x` | `[DEF]` | | | sealed |
| `RH.GroundExists.lowerAt_bottom` | `[LOWER]` | | | sealed |
| `RH.GroundExists.groundState_exists_of_one_lt` | `[GROUND]` | `1 < x` | `minimizingCompact` | sealed |
| `RH.Connections.NullWindow.riemannHypothesis_of_lowerAt_tendsto` | `[RH]` | lower bounds `m_k → 0` at levels `→ ∞` | `allLevels_iff_rh` | sealed |
| `RH.Connections.NullWindow.groundState_pairing` | `[PAIRING]` | a ground state, a window of a lower level | `weilBInf_eq_weilB` | sealed |
| `RH.Connections.NullWindow.riemannHypothesis_of_overlap` | `[RH]` | ground states; windows `h_k`; `\|∫θ_k h_k\| ≥ δ`; `B_∞(h_k, θ_k) → 0` | `groundState_pairing`, `riemannHypothesis_of_lowerAt_tendsto` | sealed |
| `RH.Connections.NullWindow.riemannHypothesis_of_nearNull_overlap` | `[RH]` | the same with `NearNull` windows, `ε_k → 0` | `riemannHypothesis_of_overlap` | sealed |
| `RH.Connections.NullWindow.nearNull_mol_xiCut` | `[BOUND]` | a window `ρ` | | sealed: the mollified cuts of `Φ` are `NearNull` |
| `RH.Connections.NullWindow.riemannHypothesis_of_kernel_overlap` | `[RH]` | ground states; `\|∫θ_k (ρ ⋆ Φ_X)\| ≥ δ` | `nearNull_mol_xiCut`, `riemannHypothesis_of_nearNull_overlap` | sealed |
| `RH.Connections.NullWindow.riemannHypothesis_of_cut_overlap` | `[RH]` | ground states; `\|∫θ_k xiCut((log x_k)/2 − 1)\| ≥ δ` | `exists_bump_close`, `abs_overlap_sub_le`, `riemannHypothesis_of_kernel_overlap` | sealed |
| `RH.GroundExists.riemannHypothesis_of_ground_overlap` | `[RH]` | levels `x_k > 1`, `→ ∞`; `[OPEN OVERLAP-cut]` | `riemannHypothesis_of_compact_cut_overlap` (ground states from `minimizingCompact`) | sealed |
| `RH.GroundExists.widen_core_ge_three_of_ground_overlap` | `[WIDEN≥3]` | the same | `riemannHypothesis_of_ground_overlap`, `widen_core_iff_riemannHypothesis` | sealed |

## This folder

### `KernelOverlap.lean`: the kernel uncut (no `xiCut` in the input)

| statement | label | needs | stitches onto |
|---|---|---|---|
| `RH.OverlapGap.abs_overlap_kernel_sub_cut_le` | `[BOUND]` | unit `L²` `θ` in `[−a, a]`, `X ≥ 0`: `\|∫θΦ − ∫θ xiCut X\| ≤ (a + ½) C₀ e^{−3X}` | `abs_xiTail_le_exp`, `integral_abs_le_of_unit` |
| `RH.OverlapGap.riemannHypothesis_of_xiKernel_overlap` | `[RH]` | ground states `θ_k` at levels `→ ∞`; `\|∫θ_k Φ\| ≥ δ` | `abs_overlap_kernel_sub_cut_le`, `riemannHypothesis_of_cut_overlap` |
| `RH.OverlapGap.riemannHypothesis_of_ground_xiKernel_overlap` | `[RH]` | levels `x_k > 1`, `→ ∞`; `[OPEN OVERLAP-Φ]` | `groundState_exists_of_one_lt`, `riemannHypothesis_of_xiKernel_overlap` |
| `RH.OverlapGap.widen_core_ge_three_of_ground_xiKernel_overlap` | `[WIDEN≥3]` | the same | `riemannHypothesis_of_ground_xiKernel_overlap`, `widen_core_iff_riemannHypothesis` |

### `ApproxGround.lean`: approximate ground states

| statement | label | needs | stitches onto |
|---|---|---|---|
| `RH.OverlapGap.IsApproxGround x m η ψ` | `[DEF]` | | |
| `RH.OverlapGap.isApproxGround_of_isGroundState` | `[GROUND]` | a ground state: it is approximate of width 0 | |
| `RH.OverlapGap.approxGround_pairing` | `[PAIRING]` | up to `η (∫h²)^{1/2}` | `weilBInf_eq_weilB` |
| `RH.OverlapGap.riemannHypothesis_of_approx_overlap` | `[RH]` | widths `η_k → 0`; windows with `∫h_k² ≤ B`; `B_∞(h_k, ψ_k) → 0`; overlap `≥ δ` | `approxGround_pairing`, `riemannHypothesis_of_lowerAt_tendsto` |
| `RH.OverlapGap.riemannHypothesis_of_approx_nearNull_overlap` | `[RH]` | the same with `NearNull` windows | `riemannHypothesis_of_approx_overlap` |
| `RH.OverlapGap.abs_mol_normed_xiCut_le` | `[BOUND]` | normalised bump, radius `≤ 1` | |
| `RH.OverlapGap.integral_sq_mol_xiCut_le` | `[BOUND]` | the same: `∫(ρ ⋆ Φ_X)²` bounded at every cut | `abs_mol_normed_xiCut_le` |
| `RH.OverlapGap.riemannHypothesis_of_approx_kernel_overlap` | `[RH]` | approximate ground states, widths `→ 0`; overlap with `ρ ⋆ Φ_X` | `nearNull_mol_xiCut`, `integral_sq_mol_xiCut_le`, `riemannHypothesis_of_approx_nearNull_overlap` |
| `RH.OverlapGap.riemannHypothesis_of_approx_cut_overlap` | `[RH]` | approximate ground states, widths `→ 0`; `\|∫ψ_k xiCut\| ≥ δ` | `abs_overlap_sub_le`, `riemannHypothesis_of_approx_kernel_overlap` |
| `RH.OverlapGap.riemannHypothesis_of_approx_ground_overlap` | `[RH]` | levels `→ ∞`; widths `η_k → 0`; `[OPEN APPROX]` | `riemannHypothesis_of_approx_cut_overlap` |
| `RH.OverlapGap.widen_core_ge_three_of_approx_ground_overlap` | `[WIDEN≥3]` | the same | `riemannHypothesis_of_approx_ground_overlap`, `widen_core_iff_riemannHypothesis` |

### `OverlapGap.lean`: the overlap from a gap

| statement | label | needs | stitches onto |
|---|---|---|---|
| `RH.OverlapGap.GapForm x m Δ θ` | `[DEF]` | | |
| `RH.OverlapGap.overlap_sq_of_gap` | `[OVERLAP]` | `GapForm`, `Δ > 0`: `(∫θu)² ≥ ∫u² − (W(u) − m∫u²)/Δ` | |
| `RH.OverlapGap.xiCut_window_of_level` | `[WINDOW]` | `x ≥ e²` | `xiCut_isWindow` |
| `RH.OverlapGap.riemannHypothesis_of_gap` | `[RH]` | levels `≥ e²`, `→ ∞`; `[OPEN GAP]` | `overlap_sq_of_gap`, `riemannHypothesis_of_ground_overlap` |

## The open inputs, and which gives which

| label | the input | it gives | by |
|---|---|---|---|
| `[OPEN OVERLAP-Φ]` | every ground state at the bottom of levels `x_k → ∞` has `\|∫θ Φ\| ≥ δ` | `[OPEN OVERLAP-cut]` with `δ/2`, from some level on | `abs_overlap_kernel_sub_cut_le` (inside `riemannHypothesis_of_xiKernel_overlap`) |
| `[OPEN OVERLAP-cut]` | every ground state at the bottom has `\|∫θ xiCut((log x_k)/2 − 1)\| ≥ δ` | `[RH]`, `[WIDEN≥3]` | `riemannHypothesis_of_ground_overlap` |
| `[OPEN APPROX]` | at each level one approximate ground state at the bottom, width `η_k → 0`, with `\|∫ψ xiCut\| ≥ δ` | `[RH]`, `[WIDEN≥3]` | `riemannHypothesis_of_approx_ground_overlap`; `[OPEN OVERLAP-cut]` gives it with width 0 (`groundState_exists_of_one_lt`, `isApproxGround_of_isGroundState`) |
| `[OPEN GAP]` | `GapForm` with one `Δ` for every ground state, and `δ² ≤ ∫Φ_k² − (W(Φ_k) − bottom ∫Φ_k²)/Δ` | `[OPEN OVERLAP-cut]` | `overlap_sq_of_gap` (inside `riemannHypothesis_of_gap`) |

To close `widen_core_ge_three` from here: prove one of the `[OPEN …]` inputs for one sequence of levels `x_k → ∞`, and
apply the `[WIDEN≥3]` statement of its row at `n`, `hn`, `h`. Each of them is of RH's strength (its door gives RH).

## Quick tests on the inputs (numbers as measured; not bounds)

`scratch/`, `ζ`, the door's full even form on the first 64 and 80 even Legendre modes of the window, dps 100; `θ₀` the
basis's ground vector (the basis's, not the form's ground state).

| level | `\|∫θ₀ xiCut\|` (J = 80; 64) | `\|∫θ₀ Φ\|` (J = 80; 64) | `∫xiCut²` | `∫_{window} Φ²` |
|---|---|---|---|---|
| 2 | | 0.550582; 0.550582 | | 0.311721 |
| 3 | | 0.561387; 0.561387 | | 0.319686 |
| 4 | | 0.563484; 0.563484 | | 0.319751 |
| 8 | 0.564982; 0.564982 | 0.565060; 0.565060 | 0.319629 | 0.319752 |
| 10 | 0.565199; 0.565201 | | 0.319727 | |
| 12 | 0.565294; 0.565309 | 0.565297; 0.565312 | 0.319747 | 0.319752 |
| 16 | 0.565409; 0.565446 | 0.565409; 0.565446 | 0.319752 | 0.319752 |
| 20 | 0.565463; 0.565463 | | 0.319752 | |
| 24 | 0.565459; 0.565403 | 0.565459; 0.565403 | 0.319752 | 0.319752 |

`xiCut_overlap.py` (the Lean `xiCut`: `xiKernel · smoothTransition(((X+1)² − u²)/((X+1)² − X²))`, `X = (log x)/2 − 1`;
needs `x ≥ e²`) and `CUT=sharp` (the kernel on the whole window), outputs `xiCut_overlap.out`, `sharp_overlap.out`.
The basis does not resolve the eigenvectors from level 12 on (J = 64 and 80 differ in the 5th digit there).
