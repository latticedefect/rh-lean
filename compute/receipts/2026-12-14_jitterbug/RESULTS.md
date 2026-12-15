# jitterbug — results (2026-12-14)

VERDICT: positive

Every part of the hypothesis holds and no stop condition is hit. The twist family `P(t)` is a 3-design at every
rational grid point and exactly a 5-design at `t = φ^{±1}`, never a 6-design; the symmetric screw jitterbug is `P(t)`
up to similarity at every angle; with no symmetry imposed, the screw motions about the eight fixed axes are locally the
family alone (Jacobian rank 15 of 16 at every family point sampled, and 200 of 200 random starts converge onto it).
The free hinged mechanism, without the axes, has 6 internal infinitesimal degrees of freedom, so "Fuller's jitterbug"
is the axis-constrained motion, not the bare mechanism.

| quantity | value |
|---|---|
| defects `Σ x^a y^b z^c − 12 ρ^k ⟨x^a y^b z^c⟩` over `ℚ[t]`, degrees 1, 2, 3, 5, 7 | all zero identically (`isDesign_three`) |
| degree-4 defects | 6 nonzero, each `8/5` or `−4/5` times `(t² − t − 1)(t² + t − 1) = t⁴ − 3t² + 1` (`isDesign_five_iff`) |
| degree-6 defects | 10 nonzero; their gcd with `t⁴ − 3t² + 1` is 1 (`not_isDesign_six`); `x²y²z²` alone has defect `−(4/35)(1 + t²)³` |
| moments against `RH.Jitterbug.mom_P` | equal for all 120 monomials of degree ≤ 7 |
| strength on the grid `t = k/1000`, `k = 0..3000` | 3 at all 3001 points (`t = 0` included, the doubled octahedron) |
| `Σ x⁴ − 3 Σ x²y² = 4(t⁴ − 3t² + 1)`, sign changes on the grid | exactly two, in `(0.618, 0.619)` and `(1.618, 1.619)` |
| strength at `t = φ⁻¹`, `φ` (exact, `ℚ(√5)`, tested to 7) | 5, 5 |
| strength at `t = 1`, `t = 0` | 3, 3 |
| cuboctahedron `P(1)`, `ρ = 2` | `Σ x² = 8` (sphere 8); `Σ x⁴ = 8` (sphere 48/5); `Σ x²y² = 4` (sphere 16/5); `Σ x⁶ = 8` (96/7); `Σ x²y²z² = 0` (32/35) |
| icosahedron `P(φ⁻¹)`, `ρ = (5 − √5)/2` | `Σ x² = 10 − 2√5`, `Σ x⁴ = 18 − 6√5`, `Σ x²y² = 6 − 2√5`, all equal to the sphere; degree 6 differs (`Σ x⁶ = 40 − 16√5` against `(300 − 120√5)/7`) |
| symmetric screw jitterbug, 145 angles, deviation from `|x| P(|y/x|)` | max `4.6e−16` (`fuller_jitterbug`) |
| `cos θ − (1 + t)/(2√(t² − t + 1))`, `|θ| ≤ 60°` | max `2.2e−16` (`twist_cos`) |
| twist angle of the golden states | `t = φ⁻¹` at `θ = −22.238756°`, `t = φ` at `+22.238756°`, `cos² θ = 0.856762745781 = (7 + 3√5)/16` (`twist_cos_sq_golden`) |
| sign of `t = y/x` along the screw family | `t ≥ 0` for `|θ| ≤ 60°`; `t < 0` (triangles across the centre plane) for `60° < |θ| < 120°`; period 180° in `θ` |
| no symmetry imposed: Jacobian rank at 12 family angles and at the cuboctahedron and octahedron | 15 of 16 at every one (smallest other singular value ≥ 0.87) |
| 200 random starts, least squares | 200 on the family, 0 off, 0 unconverged |
| free hinged mechanism (36 hinge equations, 48 unknowns), internal infinitesimal freedom | 6 at the cuboctahedron, 6 at the icosahedron, 6 at the octahedron |

Read: (a) and (b) are the Lean statements `isDesign_three`, `isDesign_five_iff`, `not_isDesign_six`, `mom_P` checked
in exact arithmetic, plus the grid. On a rational grid the strength is 3 everywhere, as it must be, since the golden
twists are irrational; the sign changes of the degree-4 defect bracket them. (c1) is `fuller_jitterbug` checked
numerically, including the branch `60° < |θ| < 120°` where `t = y/x < 0`: there the vertex set is still `|x| P(|t|)`,
but the hinged triangles are the other eight triangles of that point set (they cross the centre plane), which is why
the Lean similarity statement is about the twelve vertices. (c2) is not in the Lean: without imposing the mirror
symmetry, turning each triangle about and sliding it along its own fixed axis while keeping the twelve hinges leaves
only the one-parameter family near every sampled state, and random starts all land on it. This is local and sampled,
not a proof. (c3) says the bare hinged mechanism (no axes) is much freer: six internal infinitesimal motions at each of
the three named states. So the identification "Fuller's jitterbug = the twist family up to similarity" holds for the
motion in which each triangle turns about its own axis (proved with the symmetry in Lean; checked here without it), not
for arbitrary motions of eight hinged triangles.
