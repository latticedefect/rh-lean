# jitterbug_states: one object, its states, and the motion between them (2026-11-18)

Tom, 2026-11-18: "I know what the sheet swap iss", "the colour sheet swaps is the miller plannse odurin the jitterbug we have a ton of the 4
corners and hardnold and what is going on ..", "and turok", "but we've given it motion and action now", "and geometry as it transitions",
"yeah well that are measuring different phases", "or states of the object", "Yes, write the Lean", "but it goes down further it like the
IR / UV convergence", "yeah but it allso moves the rectangles and exapand them".

## Read first (the record)

- `d_motion/NOTES.md` "The sheet swap on the jitterbug" (another session, the same day): the jitterbug's 12 points `(0, ±x, ±y)` and
  cyclic shifts with `x² − xy + y² = 1`, the record's Eisenstein norm (`Thermo47.enorm`); the sheet swap `s(x, y) = (x, x − y)`; at the
  icosahedron `s` is `√5 ↦ −√5`; the colours red, green, blue are the `{100}` planes, each holding a 4-corner rectangle.
- The thesis, `thesis_other/04_substrate/chapter.md`: the face twist (script 67, `cos²θ(t) = (1 + t)²/(4(t² − t + 1))`); the
  Hartnoll–Yang billiard (receipts 83, 85, 86): walls `Re τ = 0` (`β₁ = 0`), `|τ| = 1` (`β₂ = β₃`), `Re τ = ½` (`β₁ = β₂`), corners
  `τ = i` and `τ = ρ`, cusp; Turok's modulus `j(X) = 256 (X − 3)³/(X − 4)` and its table (flat `X = 0`, isotropic `X = 3`, Einstein
  static `X = 4` at the cusp, the second `D = −4` root `X = 9/2`); "Hartnoll's parity is the root number, which is our sheet swap, which
  is Turok's CPT sign" (at level 1).
- `RH.DLadder.Low` (sealed): `Z_{ℤ²} = 4 ζ L(χ₋₄)`, `d2_lines_of_rh`, `grh_strip_of_d2_lines`; `RH.DimensionCollapse.rh_of_strip`.

## Quick tests (not receipts; `d_motion/scratch/`)

`colour_corners.py` (`.out`): at the icosahedron `√5 ↦ −√5` times `φ` is each of the three axis transpositions (the `{110}` mirrors,
Hartnoll's wall reflections), exactly; the `{111}` triangles have sides `√2` at every stage (`τ = ρ`, `j = 0`); each colour rectangle read
as `τ = i y/x` runs along `Re τ = 0`.

`colour_motion.py` (`.out`), along the face twist `α` from the cuboctahedron:

| α | state | symmetry order | τ of the colour rectangle | S = log t | j | Turok's real roots X |
|---|---|---|---|---|---|---|
| 0 | cuboctahedron | 48 | i | 0 | 1728 | 0, 9/2, 9/2 |
| ±22.2388° | icosahedra | 120 | iφ^{±1} | ±0.48121 = ±log φ | 26766.0488 | −7.6927, 4.0098, 12.6828 |
| ±30° | 1 : 2 rectangle | 24 | 2i | ±log 2 | 287496 = 66³ | −31.0009, 4.0009, 36 |
| ±60° | octahedron | 48 (each point doubled; 3072 relabellings) | cusp | ±∞ | ∞ | → 4 |

Between the special states the order is 24. The −30° state `(2, 1)/√3` is the branch point of the record's sheet swap.

## In Lean: `JitterbugStates.lean` (`JitterbugStates.out`)

`RH.JitterbugStates`, 40 theorems (33 `theorem`, 7 `lemma`), the printed ten on `[propext, Classical.choice, Quot.sound]`.
- The motion: `normSq_eis` (`|x + yω|² = x² − xy + y²`), `triangle_rigid` (each of the 8 triangles has all three sides of square
  `2(x² − xy + y²)`), `faceTwist_cub`, `faceTwist_oct` (the thesis's two face-twist formulas are the angles of `1 + tω` from the units
  `1 + ω` and `1`), `faceTwist_golden` (`(7 + 3√5)/16`), `faceTwist_golden_oct` (`5/8`).
- The states: `int_states` (over `ℤ` the curve is the record's `Thermo47.eunits`, through the frozen `eunits_mem`), `eunits_eq` (the six),
  `six_states` (the record's `eunits_card`).
- The configurations: `config_mirror` (exchanging `x` and `y` is the reflection swapping two coordinates), `ends_meet` (the two end
  states are one octahedron).
- Shape, action, area (stage `t > 0`, `stageX`, `stageY`, `stage_on_curve`, `stage_shape`): `action t = log t`, `action_inv`,
  `action_one`, `action_atTop` (UV, `+∞`), `action_zero` (IR, `−∞`); `area t = 4t/(t² − t + 1)` (`area_eq`), `area_le` (at most 4,
  `area_one`: the cuboctahedron is the most expanded state), `area_inv` (the mirror keeps the area), `area_golden` (`2φ`), `area_atTop`,
  `area_zero` (the area collapses at both ends).
- `branch_point` (`(2/√3, 1/√3)`: on the curve, the sheets meet, the sheet swap fixes it); `turokJ_values` (`1728, 1728, 0, 287496 = 66³`
  at `X = 0, 9/2, 3, 36`); `hartnoll_wall` (on `Re τ = 0`, `β₁ = 0` and `β₂/β₃ = 1/y²`).
- The door (§5): `rectForm`, `colourSpectrum x y` (the colour rectangle's regularised theta, pole `1/(4xy u²)`); `colourSpectrum_cub`
  (at the cuboctahedron it is the record's `P2reg (2u)`), `mellin_colourSpectrum_cub` (`2^{−s}` times the `D = 2` transform),
  `d2_lines_of_cuboct_lines`, **`riemannHypothesis_of_cuboct_lines`** (through the sealed `grh_strip_of_d2_lines` and `rh_of_strip`),
  `cuboct_lines_of_rh` (through the sealed `d2_lines_of_rh`), **`cuboct_lines_iff`**.

The door's open input: the cuboctahedron state's spectrum has every zero in `0 < Re s < 2` on `Re s = 1`. By `cuboct_lines_iff` that is RH
together with GRH for `L(χ₋₄)`, so it is RH-strength; it is the record's `D = 2` input read at a state of the motion.

## What is not shown

- Reading a colour rectangle as the lattice cell `τ = i y/x` (and so as a point of Hartnoll–Yang's billiard, and Turok's `X` at it) is
  a reading; Lean has the rectangle's form, spectrum and area, and Hartnoll's eq. (3) on the wall, not an identification of the motion with
  their dynamics. `S = log t` is the hyperbolic length along the wall, not an action derived from their equations.
- Only the cuboctahedron state has a door. The other states' spectra (`colourSpectrum x y` at `t = φ`, `t = 2`) are defined and not
  factored; the triangles' state (`τ = ρ`, the hexagonal lattice, `ζ · L(χ₋₃)` in the record's `Thermo47.theta_A2_dirichlet`) is the
  next door to try against the sealed `ℚ(√−3)` route (`RH.EisChain`).
- Past the octahedron the Eisenstein rotation enters the other branch (`x² + xy + y² = 1` in absolute values, the great-icosahedron
  side); `d_motion`'s fold to the tetrahedron and the triangle is a different, numerically found path. Neither is in this file.
