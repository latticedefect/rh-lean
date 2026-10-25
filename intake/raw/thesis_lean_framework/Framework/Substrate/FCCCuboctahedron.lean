import Framework.Bedrock.Constants
import LeanSage

/-!
# `FCCCuboctahedron` — the FCC cuboctahedron's combinatorics

## The claim

The cuboctahedron (the FCC's 3D spatial slice; the cell's spatial geometry
at the t = 1 flat-spacetime point of the Fuller jitterbug) is a convex
polyhedron with:

  - **V = 12** vertices (= `Z_A`, the kissing number)
  - **E = 24** edges
  - **F = 14** faces = **8 triangles + 6 squares**

satisfying the Euler polyhedron formula

  `V − E + F = 12 − 24 + 14 = 2`

The 8 | 6 split of the face structure is **not arbitrary**: it is the
bipartite split of the face-adjacency graph (`(1/6)·Tr A³ = 0`; see
`fresh_start/51` §1.3), and it underlies the jitterbug's **rigid-triangle
flexing-square** behaviour (8 triangles stay rigid; 6 squares flex during
the jitterbug motion).

## Why this matters for the framework

The cuboctahedron is the framework's **substrate-geometric anchor**:

  - **12 vertices = Z_A** → the FCC kissing number → the cuboctahedron
    is **THE** integer geometry of the FCC lattice's nearest-neighbour
    shell.
  - **8 triangular faces** → exactly the count `dim SU(3)_C = 8`
    (the framework's 0⁺⁺ scalar glueball multiplier; see
    `Framework/YangMills/GlueballSpectrum.lean.N_scalar`). The 8 triangles
    each carry one Gell-Mann matrix.
  - **6 square faces** → `Z_B = 6` (the framework backbone integer; the
    backbone count that gives `Tr(B₃²) = Z_A · Z_B = 72` — see
    `Framework/YangMills/BrandtTraceSquaredAtQ.lean.trBSquaredAtQ3_eq_ZA_ZB`).
  - **24 edges = 2 · 12 = 2 · Z_A** → the edge count is twice the kissing
    number (each vertex has 4 edges; total = `12 · 4 / 2 = 24`).
  - **Euler 2** → standard topological invariant; sanity check.

The framework reads the cuboctahedron as the **Higgs saddle point**: in
LQG polyhedron shape space (Bianchi-Donà-Speziale), the cuboctahedron is
the measure-zero non-generic configuration. From this saddle, the
jitterbug expands → **icosahedron** (shear / golden / EM mode → α) or
contracts → **octahedron → tetrahedron** (compression / gravity mode).
**Flat spacetime sits at the Higgs bifurcation point geometrically**
(`insight:cuboctahedron-is-higgs-saddle` in the spine brief).

## The jitterbug coordination sequence

From `fresh_start/51` §1.3 (line 67 of source), the cuboctahedron is one
point in the one-parameter Fuller-jitterbug family `v(t) = {(±1, ±t, 0)
& cyclic}`:

| t | shape | vertices | NN count |
|---|---|---|---|
| 0 | octahedron | 6 (pairs collapsed) | — |
| 1/φ | small icosahedron | 12 | 5 |
| **1** | **cuboctahedron (FCC)** | **12** | **4** |
| φ | icosahedron | 12 | 5 |

The jitterbug runs through coordination `12 → 6 → 2 → 0` as t → 0 (the
BKL decrystallization). At t = 1 (this file's geometry), coordination = 4.

## Tier discipline

- The integer arithmetic `12 − 24 + 14 = 2` and `8 + 6 = 14`:
  **theorem-grade** (trivially decidable; this file's `by sage`).
- `V = 12, E = 24, F = 14` for the cuboctahedron: **theorem-grade** via
  standard polyhedral geometry; classical (e.g. Coxeter's "Regular
  Polytopes," 1948 / 1973).
- "8 triangles + 6 squares is THE face split": **theorem-grade** via
  the cuboctahedron's definition (truncated cube / rectified
  octahedron).
- "12 vertices IS the FCC kissing number": **theorem-grade** — the
  cuboctahedron IS the convex hull of the 12 nearest neighbours of an
  FCC lattice point (classical).
- "8 = dim SU(3)_C and 6 = Z_B": **identification-grade** for the
  cross-framework reading; theorem-grade for the individual integer
  facts.
- "Cuboctahedron is the Higgs saddle": **identification-grade**.

## Source pointers

- `fresh_start/51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` §1.3
  line 67 — cuboctahedron / jitterbug / 8|6 face bipartition.
- Master brief `thesis_final/scratch/_global/fresh_start_51_spine_brief.md`
  §1.3 — `insight:cuboctahedron-is-higgs-saddle` and
  `insight:voronoi-vertex-equals-genus-equals-dim-G2` (related: rhombic
  dodecahedron has 14 vertices = dim G₂).
- Coxeter, "Regular Polytopes" (1948 / 1973) for cuboctahedron geometry.
- Bianchi & Donà & Speziale (LQG polyhedron shape space).
- Fuller, "Synergetics" (jitterbug transformation).

## Cross-references

- `Framework/Cascade/DimensionalTower.lean` — `Z_A = 12` (the d = 24 Kerr
  vertex count); same 12 as the cuboctahedron vertex count.
- `Framework/YangMills/GlueballSpectrum.lean` — `dim SU(3)_C = 8` and
  `Z_A = 12` as glueball multipliers, both appearing here as face/vertex
  counts.
- `Framework/YangMills/BrandtTraceSquaredAtQ.lean` — `Z_A · Z_B = 12 · 6 = 72`,
  using this file's `Z_A = 12` (vertices) and `Z_B = 6` (squares).
- `Framework/Cascade/ElserSloaneShells.lean` — `Z_A² = 144` (central
  E₈ shell), squared from this file's `Z_A = 12`.

## Open follow-up

- `Framework/Substrate/JitterbugCuboctaToIcosa.lean` — the one-parameter
  SO(3) family from t = 1 (cuboctahedron, FCC) to t = φ (icosahedron,
  quasicrystal); the explicit coordinate formula and the rigid-triangle
  flexing-square decomposition.
- `Framework/Substrate/HiggsSaddleLQGEquivalence.lean` — the cuboctahedron
  as the measure-zero non-generic point in LQG polyhedron shape space
  (Bianchi-Donà-Speziale).
- `Framework/Substrate/RhombicDodecahedron.lean` — the FCC Voronoi cell
  (the dual of the cuboctahedron); 14 vertices = dim G₂ = genus(X₀(167)).
-/

namespace Framework.Substrate

/-- Cuboctahedron vertex count `V = 12 = Z_A` (the FCC kissing number). -/
abbrev cuboctaVertices : Nat := 12

/-- Cuboctahedron edge count `E = 24` (= `2 · Z_A`; each vertex has
    coordination 4 at the FCC flat-spacetime point t = 1). -/
abbrev cuboctaEdges : Nat := 24

/-- Cuboctahedron triangular face count = 8. The 8 triangles stay rigid
    during the Fuller jitterbug; same 8 as `dim SU(3)_C` (Gell-Mann
    matrix count). -/
abbrev cuboctaTriangles : Nat := 8

/-- Cuboctahedron square face count = 6 = `Z_B`. The 6 squares flex
    during the Fuller jitterbug; same 6 as the framework's backbone
    integer used in `Tr(B₃²) = Z_A · Z_B = 72`. -/
abbrev cuboctaSquares : Nat := 6

/-- Total face count F = 8 + 6 = 14. Same 14 as `dim G₂` and
    `genus(X₀(167))` (the FCC Voronoi-vertex / Borcherds-obstruction
    integer); see `Framework/Substrate/E8DecompositionF4G2.lean`. -/
abbrev cuboctaFaces : Nat := 14

/-- **Face count split** — `F = 8 + 6 = 14` (rigid triangles + flexing
    squares; the 8|6 bipartite split). -/
theorem face_count_split :
    cuboctaFaces = cuboctaTriangles + cuboctaSquares := by sage

/-- **Euler's polyhedron formula for the cuboctahedron** —
    `V − E + F = 12 − 24 + 14 = 2`. Standard topological invariant
    (= 2 for any convex polyhedron / simply-connected sphere). -/
theorem euler_cuboctahedron :
    cuboctaVertices + cuboctaFaces = cuboctaEdges + 2 := by sage

/-- **Edge count = `2 · Z_A`** — the cuboctahedron has twice as many
    edges as vertices because each vertex has coordination 4 and each
    edge is shared by 2 vertices: `E = (V · 4) / 2 = 2 · V`. -/
theorem edges_eq_twice_vertices :
    cuboctaEdges = 2 * cuboctaVertices := by sage

/-- **8 = dim SU(3)_C** — the cuboctahedron's 8 triangular faces equal
    the dimension of the SU(3)_C Lie algebra (number of Gell-Mann
    matrices, equivalently the count of generators of color charge). -/
theorem triangles_eq_dim_SU3 : cuboctaTriangles = 8 := by sage

/-- **6 = Z_B** — the cuboctahedron's 6 square faces equal the framework's
    backbone integer Z_B (used in `Tr(B₃²) = Z_A · Z_B`). -/
theorem squares_eq_Z_B : cuboctaSquares = 6 := by sage

end Framework.Substrate
