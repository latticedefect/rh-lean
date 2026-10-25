import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `DescartesBudget` — the closure budget is 4π, blind to the angle

Formalizes receipt 111-D (2026-07-02): the Descartes angular-deficit totals of
the framework's polyhedra all equal `4π` exactly, and — the load-bearing case —
the rhombic dodecahedron's total is `4π` **identically in the rhombus angle**
`a`: the `arccos(1/3)` cancels symbolically. This is the exact content of
"π is the closure budget (topological); ℏ is the angular residue
(`2π − 5·arccos(1/3)`, Niven-protected)" — the budget does not see the angle,
so no deformation of the angle can change it (the production lens, `proof.md`
2026-07-02).

All six identities are linear in `π` (and `a`), closed by `ring`.
-/

namespace ClassicalRH.Confluence.DescartesBudget

open Real

/-- Tetrahedron: 4 vertices, three π/3 angles each. -/
theorem tetrahedron_deficit : 4 * (2 * π - 3 * (π / 3)) = 4 * π := by ring

/-- Cube: 8 vertices, three π/2 angles each. -/
theorem cube_deficit : 8 * (2 * π - 3 * (π / 2)) = 4 * π := by ring

/-- Octahedron: 6 vertices, four π/3 angles each. -/
theorem octahedron_deficit : 6 * (2 * π - 4 * (π / 3)) = 4 * π := by ring

/-- Icosahedron: 12 vertices, five π/3 angles each. -/
theorem icosahedron_deficit : 12 * (2 * π - 5 * (π / 3)) = 4 * π := by ring

/-- Cuboctahedron (the IR fixed point): 12 vertices, angles π/3, π/2, π/3, π/2. -/
theorem cuboctahedron_deficit :
    12 * (2 * π - (π / 3 + π / 2 + π / 3 + π / 2)) = 4 * π := by ring

/-- **The rhombic dodecahedron (FCC Voronoi cell): the total deficit is `4π`
identically in the rhombus acute angle `a`** — 6 vertices meeting four acute
angles, 8 vertices meeting three obtuse (`π − a`) angles; the `a` cancels.
The closure budget is blind to `arccos(1/3)`: π is topological, the
tetrahedral gap is the angular residue it cannot absorb. -/
theorem rhombic_dodecahedron_deficit (a : ℝ) :
    6 * (2 * π - 4 * a) + 8 * (2 * π - 3 * (π - a)) = 4 * π := by ring

end ClassicalRH.Confluence.DescartesBudget
