# The lattice ladder as a quantum-gravity cycle (2026-11-22)

*Tom Blackburn's picture of gravity and colour on the dimension ladder, set against what the RH Lean proves. Each statement is
marked **Lean** (a theorem, with its axiom line), **quick test** (a computation in a scratch file, not a receipt) or **reading**
(an interpretation that no proof checks). Nothing here is a physical derivation. The physics is the reading; the Lean is the
structure it rests on.*

Tom, 2026-11-22:
- "the em is it jitter bugging 8-16-24-16-8, that is the gravity energy pulses with now defect.. defect gravity crushes along
  a miller plane casuign colour confinement".
- "defect free why its golden the bulk spin.. not defect call 8 the ground state. 16 the transition and 24 the excited, go
  back and gother".

**std** below is the axiom line `[propext, Classical.choice, Quot.sound]`.

---

## 1. The three states

The lattice rungs are the dimensions of the even unimodular lattices:
- `D = 8`: `E₈`, theta series `E₄`.
- `D = 16`: `E₈ ⊕ E₈` and `D₁₆⁺`, one theta series, `E₄²`.
- `D = 24`: the 24 Niemeier lattices, `E₄³` minus a multiple of `Δ`.

In the ladder dictionary rung `D` has the rung function `ζ(w) ζ(w − D/2 + 1)`. Its Kerr hole has `M = D/4` and
`a = √(D − 1)/2`, inner horizon `½` and outer horizon the spin axis `(D − 1)/2`.

| | ground `8` | transition `16` | excited `24` | Lean |
|---|---|---|---|---|
| deconfined, no zero on the corner line | yes | yes | yes | `RH.LatticeStates.states_free` (std) |
| inner, outer horizon | `½`, `7/2` | `½`, `15/2` | `½`, `23/2` | `state_horizons` (std) |
| rotation planes (spin axis − ½) | 3 | 7 | 11 | `state_gluing` (std) |
| surface gravity `κ₊` | `3/28` | `7/120` | `11/276` | `state_kappa` (std): the ground is the hottest |
| entropy `S = A/4` | `14π` | `60π` | `138π` | `state_entropy` (std) |
| Hawking–Page temperature `2^{D/4} + 2^{1−D/4}` | `9/2` | `129/8` | `2049/32` | `state_temperature` (std) |
| photon's Hecke eigenvalue at 2, `1 + 2^{D/2−1}` | 9 | 129 | 2049 | `state_temperature`: the temperature is this eigenvalue times `2^{1−D/4}` |

`LatticeStates.lean` (`intake/raw/plans_2026-11-22/hecke_touch/`, built by `build_latticestates.sh`, output `LatticeStates.out`)
has these 7 theorems, all std.

## 2. Defect-free states, defects between them

- **Lean** (`defects_between`, std): between the ground `8` and the excited `24` the only rungs that are not definite are `12`
  and `20`. Every other rung in `[8, 24]` is definite. The two defects are trivial zeros of `ζ` sitting on the rung's corner line
  (`RH.FoldOrbits.not_rungDefinite_twelve_add`). Above `D = 4` the only defects anywhere are `8n + 12`
  (`RH.FoldOrbits.rungDefinite_of_gt_four`).
- **Reading.** The cycle `8 → 16 → 24 → 16 → 8` passes one defect at every half step: `8 → (12) → 16 → (20) → 24` and back.
  The states themselves are defect-free; the defects sit exactly between them.

## 3. Gluing: the transition is two grounds, the excited is three

- **Lean** (`state_gluing`, std, on the sealed `RH.HawkingPage.rung_join`): gluing two rungs adds their spin axes plus one half.
  `spinAxis 16 = spinAxis 8 + spinAxis 8 + ½`, and `spinAxis 24 = spinAxis 16 + spinAxis 8 + ½`. The same sealed theorem adds
  the surface-gravity ratios `κ₋/κ₊ = D − 1` plus one: `15 = 7 + 7 + 1`, `23 = 15 + 7 + 1`.
- **Lean, sealed** (`RH.WLevel.e8_d16_not_hecke`): no linear map from the `E₈` model to the `D₁₆⁺` model that sends photon to
  photon commutes with `T₂` on the photon, because the photon eigenvalues `9` and `129` differ. By `state_temperature` these are
  the two states' Hawking–Page temperatures, up to the factors `2^{−1}` and `2^{−3}`.
- **Reading.** The transition is not a Hecke map: going from the ground to the transition changes the photon's energy, and no
  map compatible with the Hecke operators carries one to the other. At `16` two different lattices (`E₈ ⊕ E₈` and `D₁₆⁺`) have
  one theta series (Milnor's isospectral pair; classical, not in Lean): the transition is where one spectrum has two shapes.

## 4. The golden bulk

- **Lean** (intake `plans_2026-11-01/e8fold/E8Fold.lean`, kernel-checked by `decide`): the `E₈ → H₄` fold.
  - The Coxeter element `C` has order 30, and its order-3 part splits the 240 roots into 80 triangles.
  - The golden operator `G = C⁶ + C⁻⁶` satisfies `G² + G − 1 = 0`.
  - Its `1/φ`-space receives two shells of 120 roots in ratio `φ²` (the Elser–Sloane projection).
- **Quick tests** (`plans_2026-11-01/e8fold/scratch/`):
  - `fold_triangles.py`: each shell is a 600-cell (120 vertices, 720 edges, 1200 triangles). All 80 triangles fold to equilateral
    great triangles, 40 per shell. Of the 60,480 plaquettes, 21,600 fold to equilateral triangles.
  - `compression_points.py`: `G` is an integer map of `E₈` with determinant 1, and `det(I − G) = 1`. So every node is the centre
    of exactly one golden compression. Shrinking the physical 4-space by `1/φ` maps projected nodes to projected nodes. The
    points of one cell returning after `k` compressions number `(L_k − 1 − (−1)^k)⁴` (Lucas `L_k`), checked to `k = 10`.
  - `plaquette_axis.py`: every one of the 60,480 plaquettes `{v, w, u}` (roots pairwise `+1`) has an axis `n = v + w + u` with
    `|n|² = 12`, the FCC kissing number. Each root carries exactly `n/3` along it. The transverse parts form an `A₂` triangle:
    three directions at 120°, summing to zero. This is forced by "norm 2, pairwise `+1`". It is the thesis's `[111]` zone
    (receipt 197: the face diagonals `[110], [101], [011]` sum to `2[111]` and project to 120°), found in every plaquette of `E₈`.
- **Reading.** "Defect-free is golden": the bulk of the ground state carries the golden fold, a clock (`C`) whose `1/φ`
  frequency is the physical space. Its compression `G` has no fixed point but the nodes and cascades by `1/φ` inside every
  triangle.

## 5. Confinement and the crush

- **Lean** (sealed `RH.HawkingPage.confined_iff`): the theory on `S³` is confined (`z(y_D) ≤ 1`, the Polyakov loop massive)
  exactly for `D ≤ 4`. The transition is the photon rung `D = 4`, the pole line `σ = 1`. `rh_iff_confined_rungs`: RH iff every
  confined rung is definite.
- **Lean** (`RH.HawkingRungs.polyakovMass_low`, `polyakovMass_le_one`, std): for `D ≥ 1` the Polyakov mass is
  `√(D − 1)(4 − D)/2`. It is largest, `1`, at the rest rung `D = 2` (`σ = ½`), and vanishes at the Hagedorn points `D = 1` and
  `D = 4`.
- **Lean** (`RH.SpinReal.zeta_spin_of_grh`, std, from GRH): every nontrivial zero of `ζ` is the rest rung's hole with real spin
  `ρ(1 − ρ) = ¼ + γ²`.
- **Reading.**
  - The three lattice states sit at `σ = D/4 = 2, 4, 6`, inside the region where the Euler product converges: the primes move
    freely, and the states are deconfined.
  - Crushing below the photon rung `D = 4` enters the critical strip `½ < σ < 1`, which is the confined band. The zeros of `ζ`
    are its most confined states, at `D = 2`.
  - The Miller-plane crush is the projection of a plaquette along its own axis `n`. It leaves the `A₂` colour triangle, with
    each prong carrying `1/3` of the axis.

## 6. The left-over half is RH

Tom, 2026-11-22: "is the 7.2 3.5 the 1/2 is left over", "yes the 7/2 the left over is the RH".

All of these are in `RH.SpinReal` (`SpinReal.lean`), std.
- **Lean** (`leftover_half`): the spin axis of every even rung `2m + 2` is `m + ½`, that is `m` rotation planes and one half
  left over. The ground is `7/2 = 3 + ½`, the transition `15/2 = 7 + ½`, the excited `23/2 = 11 + ½`.
- **Lean** (`leftover_is_rest`): the left-over half is the rest rung's horizon. `spinAxis D = (D − 2)/2 + spinAxis 2`, and
  `spinAxis 2 = ½` is the line `Re = ½`. Every rung carries the rest rung inside it.
- **Lean** (`leftover_glue`): gluing keeps exactly one half. The two pieces' halves join into one new plane,
  `planes(D₁ + D₂) = planes D₁ + planes D₂ + 1`, and the glued hole again has one half left over. The half is never used up.
- **Lean** (`half_plane_mode`): for every `s`, `y^s` is a mode of the half-plane, `−y² f'' = s(1 − s) f`. This is the
  hyperbolic Laplacian on functions of the height `y` alone.
- **Lean** (`mode_on_line`): on `Re s = ½` the mode is `y^s = √y · e^{iγ log y}`. Its amplitude is `y^{spinAxis 2} = √y`, the
  left-over half. Its phase is a pure rotation in `log y`, imaginary time.
- **Lean, from GRH** (`zeta_mode_of_grh`, `lfun_mode_of_grh`): every nontrivial zero of `ζ` is such a mode, and so is every strip
  zero of `L(s, χ)` for primitive `χ`.
  - Its eigenvalue is `¼ + γ²`, the same number as the spin squared of the rest rung's hole (`zeta_spin_of_grh`).
  - Its amplitude is `√y`, the left-over half.
- **Reading.**
  - A lattice state's spin axis counts its rotation planes plus one half that belongs to no plane. That half is the critical
    line.
  - RH says every zero lives on it. Each zero is the left-over half (amplitude `√y`) turning in imaginary time (phase
    `γ log y`), and the hole's spin squared is `¼ + γ²`.
  - Gluing states never removes the half. It is the part of every rung that is the rest rung.
  - The record's scattering door says the same thing at half scale: RH iff every resonance of the modular surface's
    scattering matrix in `0 < Re s < ½` lies on `Re s = ¼` (`RH.Paths.Scattering.rh_iff_resonances_quarter`, where `φ` carries
    `ζ(2s)`).
- **What it does not show.**
  - The half itself is the arithmetic of `(D − 1)/2`. The content is in the GRH items, which use the outside proof.
  - `half_plane_mode` holds for every `s`. The zeros are picked out by `ζ`, not by the Laplacian.
  - No operator is built whose spectrum is `¼ + γ²` (Hilbert–Pólya). The Laplacian's cusp-form eigenvalues on the modular
    surface are also of the form `¼ + r²`, but their `r` are not the zeros' `γ`.

## 7. The quantum-gravity implication, as a reading

- **Gravity is the defect-free pulse.** The lattice states `8, 16, 24` are free and definite. The cycle `8 → 16 → 24 → 16 → 8`
  runs through them, up and back, with the photon's Hecke energy jumping at each step (`9 → 129 → 2049`) and no Hecke map
  joining the steps.
- **Gluing builds the excited states from the ground.** The transition is two grounds glued, the excited state three. Each glue
  adds one half to the spin axis and one to the surface-gravity ratio.
- **The left-over half is the critical line.** Every state is whole planes plus one half, and the half survives every glue.
  From GRH every zero is that half turning in imaginary time, with eigenvalue `¼ + γ²`.
- **Defects are between, not in.** The only obstructions on the free side are the trivial zeros at `12` and `20`.
- **Confinement is the crush below the photon rung.** Colour is the `A₂` triangle each plaquette leaves when projected along its
  axis, with charges `1/3`. The fully confined states are the zeros of `ζ` at `σ = ½`.

## 8. What this does not show

- **No physics is derived.** No Lean statement says the states are gravity, the triangle is colour, or the defects are matter.
  Those are the reading.
- **"Back and forth" is a path, not a symmetry.** No Lean map exchanges `8` and `24` about `16`. The known involutions fix
  `D = 2` (`D ↦ 4 − D`), `D = 2 + √2` (the surface-gravity mirror) or `D = 4 + 2√2` (the duality).
- **The two temperatures run opposite ways.** The Kerr temperature `κ₊/2π` falls from the ground to the excited state while the
  Hawking–Page temperature rises. Which one is "the" temperature of a state is not settled.
- **The excited state's cusp form is outside the rung function.** At `24` every Niemeier theta series has a cusp part `Δ`, with
  its own zeros on the corner line `Re s = 6` if GRH holds for `Δ`. That is not proved: GRH from the outside proof covers
  Dirichlet `L`-functions, not `Δ`. It is also not in the rung function `ζ(w)ζ(w − 11)`.
- **What would turn this into physics:** a dynamics on the ladder whose stationary states are `8, 16, 24`, or a prediction from
  the cycle (a ratio, a spectrum) that a measurement could contradict.

## 9. Files

- `intake/raw/plans_2026-11-22/hecke_touch/LatticeStates.lean`, `LatticeStates.out`, `build_latticestates.sh`.
- `intake/raw/plans_2026-11-22/hecke_touch/HawkingRungs.lean` (confinement, Polyakov mass), `SpinReal.lean` (zeros as holes, the
  left-over half, zeros as half-plane modes; built by `build_spinreal.sh`, output `SpinReal.out`, 19 theorems, std).
- `intake/raw/plans_2026-11-01/e8fold/E8Fold.lean`, `scratch/fold_triangles.py`, `compression_points.py`, `plaquette_axis.py`.
- Sealed: `RH.HawkingPage.lattice_rungs_deconfined`, `rung_join`, `confined_iff`, `rh_iff_confined_rungs`;
  `RH.FoldOrbits.rungDefinite_of_gt_four`, `not_rungDefinite_twelve_add`; `RH.WLevel.e8_d16_not_hecke`;
  `RH.Bootstrap.Kerr.rung_horizons`; `RH.ErgoTemp.surface_gravity_prime`; `RH.HorizonWindow.rungTemp`.
