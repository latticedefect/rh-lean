# jitterbug — 2026-12-14

Tom, 2026-12-14: "wick fold unfold?", then "Yes, build it" (the jitterbug as the twist family `P(t)`, its designs, the
Lucas orbit and the Wick reading).

The Lean is `Vendor/Whole/Dec14/Jitterbug/Jitterbug.lean` (`RH.Jitterbug`). This run checks its statements
numerically and asks the one question the Lean does not settle: whether the rigid-triangle jitterbug without the
symmetry imposed has motions other than the family. Earlier runs of the jitterbug: `2026-10-30_jitterbug` (the face
twist as a lattice path), the `d_motion` quick tests behind `plans_2026-11-18/jitterbug_states` (colour rectangles,
Turok's modulus). None computed design strengths, moments against the sphere, or the screw-motion constraint system.

## Proposal (written before the run)
- QUESTION: (a) What is the spherical design strength of the twist family `P(t)` (cyclic shifts of `(0, ±1, ±t)`) along
  a fine grid of `t ∈ [0, 3]`, and at the exact golden twists `t = φ⁻¹, φ`? (b) What are the exact moments, degree
  ≤ 6, of the cuboctahedron `P(1)` and the icosahedra `P(φ⁻¹)`, `P(φ)`, against the sphere? (c) Is the rigid-triangle
  jitterbug similar to `P(t)`: (c1) the symmetric screw jitterbug (the cuboctahedron's triangle turned by `θ` about
  `(1, 1, 1)`, slid to keep the hinge, reflected into the eight octants) against `P(t)` up to similarity; (c2) the
  screw motions with no symmetry imposed (each of the 8 triangles turned about and slid along its own fixed axis: 16
  unknowns, 36 hinge equations): the dimension of the solution set along the family, and where random starts land;
  (c3) the free hinged mechanism of 8 rigid triangles (no axes): its infinitesimal internal freedom.
- HYPOTHESIS: (a) strength exactly 3 at every rational grid point (`t = 0` included, as a multiset), exactly 5 at
  `t = φ^{±1}` in `ℚ(√5)`, never 6; the degree-4 defect is a multiple of `t⁴ − 3t² + 1` and changes sign in `[0, 3]`
  only at `φ⁻¹` and `φ`. (b) cuboctahedron: `Σ x⁴ = 8`, `Σ x²y² = 4` against the sphere's `48/5`, `16/5`; icosahedra:
  every monomial of degree ≤ 5 at the sphere's value. (c1) every symmetric screw state is `P(t)` up to similarity to
  `1e−12`, with `cos θ = (1 + t)/(2√(t² − t + 1))`. (c2) the Jacobian has rank 15 at every sampled family point (the
  solution set is locally the one-parameter family). (c3) at least 2 internal degrees of freedom (the free mechanism
  is not the jitterbug alone).
- REFUTES: (a) a rational grid point with strength ≠ 3, or strength ≠ 5 at a golden twist; (c1) a deviation > 1e−9;
  (c2) rank < 15 at a family point that is not a special state (more screw motions than the family). Stop (a Lean
  statement contradicted): the moments differ from `RH.Jitterbug.mom_P`; `P(t)` is not a 3-design at some `t`; the
  5-design locus is not `t⁴ − 3t² + 1 = 0`; `P(t)` is a 6-design somewhere; the twist cosine differs from
  `RH.Jitterbug.twist_cos`.
- NODES: (none)

## Run
- command: `sage -python compute/sage/jitterbug/jitterbug_designs.py > compute/receipts/2026-12-14_jitterbug/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9, 2026-05-04), numpy 2.4.4, scipy 1.17.1
- machine: Darwin arm64
- repo commit: d1b13bf8da3de9cb3af02f37c55c73cf9bc1b97a (script, Lean module and this file uncommitted at the run)
- parameters: (a) exact moments over `ℚ[t]` for all monomials of degree ≤ 7; rational grid `t = k/1000`,
  `k = 0..3000`, strength tested up to 7 in exact arithmetic; the golden twists in `ℚ(√5)`. (b) all even monomials of
  degree ≤ 6, exact. (c1) `θ` from −180° to 180° in steps of 2.5° (145 angles), Rodrigues rotation in float64; the
  slide puts vertex 0 of the `(+, +, +)` triangle on `x₀ = 0`. (c2) unknowns `(θ_e, s_e)` for the 8 octants, residual
  the 36 hinge coordinates; Jacobian by central differences, `h = 1e−6`; rank = singular values above `1e−6 · σ_max`;
  200 random starts (seed 20261214): a family point at a uniform angle in `[−60°, 60°]` plus `N(0, 0.3)` on all 16
  unknowns, solved by `scipy.optimize.least_squares` (tolerances `1e−15`), converged if the residual is below `1e−10`,
  on the family if the 12 vertices are within `1e−8` of `|x| P(|y/x|)`. (c3) the infinitesimal rigidity matrix
  (36 × 48) in exact arithmetic over `ℚ` and `ℚ(√5)`.
- wall time: 5.7 s
- log: log.txt. The script was run three times; between runs only one printed line changed: a hard-coded sentence
  ("`|θ| > 60°` gives `t < 0`") that the first run's own table contradicted (`t > 0` again for `|θ| > 120°`) was
  replaced by a line computed from the table, and the period of the family in `θ` was added. All other output is
  identical across the runs.
