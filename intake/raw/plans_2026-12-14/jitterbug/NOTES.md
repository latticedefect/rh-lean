# jitterbug: one twist folds the cuboctahedron through the icosahedron to the octahedron (2026-12-14)

Tom, 2026-12-14: "wick fold unfold?", then "Yes, build it" (standing instruction: put it all in the tree).

The Lean is in the tree, not here: `Vendor/Whole/Dec14/Jitterbug/Jitterbug.lean`, module
`Vendor.Whole.Dec14.Jitterbug.Jitterbug`, namespace `RH.Jitterbug`. `Vendor.lean` imports it (line 3357; this
session did not edit `Vendor.lean`). It imports Mathlib, `Vendor.Oct31.ThermoPacking`, `Vendor.Oct31.ThermoCore`,
`Vendor.Whole.Nov18.JitterbugStates`, `Vendor.Whole.Dec13.PhaseIndependence.GoldenWick`,
`Vendor.Whole.Dec13.BoostRotation.BoostRotation`, `Vendor.Whole.Dec14.CodeDescent.CodeDescent`,
`Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine`. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built
with `lake build Vendor.Whole.Dec14.Jitterbug.Jitterbug`; it compiles with no warnings. `Axioms.lean` here prints the
axioms of its 90 theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`; no `sorry`, no
`axiom`, no `native_decide`. The numerical receipt is `compute/receipts/2026-12-14_jitterbug` (script
`compute/sage/jitterbug/jitterbug_designs.py`), VERDICT positive.

## Sources (file and line)

* The family and the face twist: `intake/raw/thesis_other/04_substrate/chapter.md`, §4.3.2 "The Fuller jitterbug",
  lines 4966–5034 (`v(t)` = cyclic permutations of `(±1, ±t, 0)`, squared radius `1 + t²`, triangle edge
  `2(t² − t + 1)`, the edge-`√2` rescaling, the contact switch at `t² + t − 1 = 0`, the second moment
  `Σ v vᵀ = 4(1 + t²) I₃`), and lines 5045–5066 (the face twist `cos² θ = (1 + t)²/(4(t² − t + 1))`,
  `(7 + 3√5)/16` at `φ^{±1}`). The thesis calls the family its "realization of the cuboctahedron–icosahedron–
  octahedron part of the Fuller jitterbug" without proving it; that is proved here (§8 below). Its Lean
  (`Framework/Substrate/JitterbugTwist.lean`) was not read or used.
* The cuboctahedron: `Definitions/Def_RH_Lattice_ThermoPacking.lean` (`D3shell` line 82, `cuboct` line 94);
  `Vendor/Oct31/ThermoPacking.lean` (`D3_min_eq_cuboct_vendored` line 70, `cuboct_card_vendored` 71,
  `cuboct_kissing_vendored` 75). The node theorem `Thermo47.D3_min_eq_cuboct` is `type_of%` its vendored proof; its
  `Theorems/` module has no `.olean`, so the vendored names are used.
* The Lucas orbit: `Definitions/Def_RH_Lattice_ThermoCore.lean` (`lucas` line 29, `cheb` line 44);
  `Vendor/Oct31/ThermoCore.lean` (`cheb3_values_vendored` 26, `lucas_binet_vendored` 33, `cheb3_eq_lucas_vendored` 47,
  `forty_seven_golden_vendored` 84; the nodes `Thermo47.cheb3_eq_lucas`, `forty_seven_golden` are these, unbuilt as
  `Theorems/` modules); `Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean` (`lucasV` 73,
  `lucasV_eq_of_roots` 225, `lucas` 285, `lucas_binet` 438).
* The jitterbug states: `Vendor/Whole/Nov18/JitterbugStates.lean` (`eis` 1181, `jnorm` 1185, `den_pos` 1191, `d2` 1202,
  `cornerA` 1205, `triangle_rigid` 1213, `faceTwist_cub` 1241, `inv_gold_eq` 1265, `faceTwist_golden` 1271, `config`
  1311, `ends_meet` 1344, `stageX` 1364, `stage_on_curve` 1374).
* The golden Wick pair: `Vendor/Whole/Dec13/PhaseIndependence/GoldenWick.lean` (`theta5` 43, `tanh_log_goldenRatio`
  57, `cos_theta5` 63, `tanh_log_goldenRatio_eq_cos_theta5` 68); `Theorems/Thm_RH_PhaseIndependence_euler_bridge.lean`
  (`euler_bridge` 37: `sinh(log φ) = 1/2`, `cosh(log φ) = √5/2`).
* The boost: `Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean` (`rapidity` 55, `cosh_rapidity` 69,
  `sinh_rapidity` 76, `tanh_rapidity` 90).
* The codes: `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean` (`steiner_of_minWeight` 1266, `ham_steiner` 1310,
  `golay_steiner` 1315).

## Theorems (90)

| Theorem | Statement |
|---|---|
| `dot_eq`, `P_length`, `mem_P`, `P_ne_nil` | the dot product in coordinates; `P(t)` is a list of 12 points, listed |
| `norm_of_mem_P`, `neg_mem_P` | every point has `|v|² = 1 + t²`; `P(t)` is antipodal |
| `P_eq_config` | as a set `P(t)` is `RH.JitterbugStates.config 1 t` |
| `P_one_eq_D3_min`, `P_one_card` | `P(1)` is the twelve minimal vectors of `D₃`, `Thermo47.D3shell 2 = Thermo47.cuboct`, at the same scale; 12 points |
| `P_zero` | `P(0)` is the octahedron `±eᵢ` with each vertex listed twice |
| `Signs.sq`, `diag_vec3`, `tri_eq`, `tri_mem_P` | the eight triangles `diag(e)·{(0, 1, t), (t, 0, 1), (1, t, 0)}` and their vertices lie in `P(t)` |
| `tri_equilateral`, `edgeSq_pos`, `edge_sq` | each triangle is equilateral for every `t`, squared edge `2(t² − t + 1)` (via `triangle_rigid`) |
| `edgeSq_values` | squared edge `2` at `t = 1` and `t = 0`, `(2/φ)²` at `φ⁻¹`, `4` at `φ` |
| `edge_eq_mirror_iff` | the mirror pair `(0, 1, ±t)` is at squared distance `(2t)²`; it equals the edge iff `t² + t − 1 = 0` |
| `seed_factor`, `golden_iff`, `seed_iff`, `pos_of_golden`, `golden_norm` | `t⁴ − 3t² + 1 = (t − φ)(t − ψ)(t − φ⁻¹)(t + φ)`; for `t ≥ 0` it vanishes iff `t = φ^{±1}`; for `t ≠ 0` it is `t² + t⁻² = 3`; there `1 + t² = √5 t` |
| `cosine_of_mem`, `cos_tri` | on `P(t)` the cosine is `v·w/(1 + t²)`; triangle neighbours have cosine `t/(1 + t²)` |
| `cos_tri_one`, `cos_tri_golden` | neighbours: cosine `1/2` at `t = 1`, `1/√5` at `t = φ^{±1}` |
| `cos_mirror`, `cos_mirror'`, `cos_fifth_golden` | the pairs `(0, 1, ±t)` and `(0, ±1, t)`; at `φ⁻¹`, resp. `φ`, they are a fifth neighbour at cosine `1/√5` |
| `cuboct_kissing` | distinct points of `P(1)` have cosine `≤ 1/2` (via `Thermo47.cuboct_kissing`) |
| `dot_sq_of_mem`, `equiangular_iff` | the dot products of `P(t)` are `±(1 + t²)`, `±(1 − t²)`, `±t`; for `t ≥ 0`, `P(t)` spans six equiangular lines (squared cosines `1` or `1/5`) iff `t = φ^{±1}` |
| `mom_P` | the moments of `P(t)` in closed form |
| `IsDesign.mono`, `isDesign_three` | a design of strength `s` has every lower strength; `P(t)` is a 3-design for every `t` |
| `isDesign_five_of`, `radius_of_isDesign`, `seed_of_isDesign_four` | `t⁴ − 3t² + 1 = 0` gives a 5-design; a 4-design forces it (from `Σ x²y² = (4/5)(1 + t²)²`) |
| `isDesign_five_iff`, `isDesign_four_iff` | for `t ≥ 0`: 5-design ⟺ 4-design ⟺ `t = φ^{±1}` |
| `not_isDesign_six` | `P(t)` is never a 6-design |
| `design_strength` | for `t ≥ 0`: strength exactly 5 at `φ^{±1}`, exactly 3 elsewhere |
| `unfold_unique` | on `t ∈ [0, 1]` the 5-design occurs only at `t = φ⁻¹` |
| `isDesign_five_iff_seed` | for `t > 0`: 5-design ⟺ `t² + t⁻² = 3` |
| `octa_design`, `cube_design` | octahedron and cube: 3-designs, not 4-designs (the definition against the classical table) |
| `twist_orbit`, `twist_orbit_lucas` | if `t² + t⁻² = 3`: `t^{2^{k+1}} + t^{−2^{k+1}} = cheb 3 k = L_{2^{k+1}}` |
| `twist_forty_seven` | then `3, 7, 47, 2207` at `k = 0..3`; `t⁸ + t⁻⁸ = 47` |
| `forty_seven_of_design`, `forty_seven_golden_agrees` | a 5-design `P(t)` has `t⁸ + t⁻⁸ = 47`; at `φ` this is `Thermo47.forty_seven_golden`, and the same at `φ⁻¹` |
| `lucas_agree`, `lucasV_three_one`, `twist_lucas` | the tree's two Lucas sequences agree; `V_n(3, 1) = L_{2n}`; if `t² + t⁻² = 3` then `t^{2n} + t^{−2n} = V_n(3, 1) = L_{2n}` for all `n` |
| `design_ladder` | cuboctahedron 3-design not 4 ∧ Hamming `S(3, 4, 8)` ∧ icosahedron 5-design not 6 ∧ Golay `S(5, 8, 24)` |
| `rapidity_twist` | `rapidity(t⁻²) = −log t` (`RH.BoostRotation`, `q = t⁻²`) |
| `cos_mirror_eq_tanh`, `sin_mirror_eq_sech`, `cos_tri_eq_sech` | for `t > 0`, with `η = −log t`: the mirror pair has `cos = tanh η`, `sin = sech η`; triangle neighbours have `cos = 1/(2 cosh η)` |
| `seed_iff_sinh`, `isDesign_five_iff_rapidity` | `t² + t⁻² = 3` ⟺ `sinh² η = 1/4`; `P(t)` is a 5-design ⟺ `|η| = log φ` |
| `golden_wick` | at `t = φ⁻¹`: `η = log φ`, `sinh η = 1/2`, `tanh η` = cosine of the neighbours = `cos θ₅`, the fifth neighbour too, and neighbours meet at exactly `θ₅` |
| `cuboct_at_rest` | at `t = 1`: `η = 0` and the mirror pair is orthogonal |
| `cyc_mulVec`, `circ_mem`, `circ_axis`, `rotXY_mem`, `rotXY_axis`, `rotXY_base`, `diag_flip`, `trace_rotXY` | the circulant rotations `aI + bC + cC²` about `(1, 1, 1)`: in `SO(3)` when `a + b + c = 1`, `a² + b² + c² = 1`; the one carrying the cuboctahedron's triangle to `(0, x, y)` and its shifts |
| `P_is_screw` | every `P(t)`, scaled to edge `√2`, is a hinged symmetric screw state with `R ∈ SO(3)` fixing the axis |
| `screw_own_axis` | in a screw state each triangle `e` is the cuboctahedron's triangle `e` turned by `diag(e) R diag(e) ∈ SO(3)`, which fixes `e`, and slid along `e` |
| `cross_mulVec`, `adjugate_eq_transpose`, `rot_cross`, `dot_rot`, `cyc_eq`, `rot_commute` | `(Mu) × (Mv) = adj(M)ᵀ(u × v)`; on `SO(3)` the adjugate is the transpose, so rotations keep cross and dot products; a rotation fixing the axis commutes with the `120°` turn `C = (J − I + K)/2` |
| `mem_config_iff`, `screw_classification` | `config x y` is the eight reflections of `(0, x, y)` and its shifts; every hinged symmetric screw state has vertex set `config x y` with `x² − xy + y² = 1` |
| `config_abs`, `smul_mem_config`, `config_similar_P` | every `config x y` on the curve is `c · P(t)` for some `c > 0`, `t ≥ 0` |
| `fuller_jitterbug` | both directions together |
| `twist_cos`, `twist_cos_sq`, `twist_cos_sq_golden` | the twist angle `cos θ = (1 + t)/(2√(t² − t + 1))`; its square is `faceTwist_cub`; `(7 + 3√5)/16` at `t = φ` |

## Proved, cited, identified

Proved here (all 90, standard axioms): everything in the table. In particular:

* **The design theorem.** `P(t)` is a 3-design for every `t`, a 5-design exactly at the roots of `t⁴ − 3t² + 1`, never
  a 6-design. Tom's arithmetic checks: `Σ x⁴ = 4(1 + t⁴)`, `Σ x²y² = 4t²`, and `Σ x⁴ = 3 Σ x²y²` is
  `4(1 + t⁴) = 12t²`, i.e. `t⁴ − 3t² + 1 = 0`, `t² + t⁻² = 3`, `t = φ^{±1}` (`φ^{±2} = (3 ± √5)/2`). Both degree-4
  conditions (`x⁴` against `ρ²/5`, `x²y²` against `ρ²/15`) reduce to this one polynomial. On the fold `[0, 1]` the unfold
  is at the single twist `φ⁻¹`.
* **47.** If `t² + t⁻² = 3` then `t^{2^{k+1}} + t^{−2^{k+1}}` is `3, 7, 47, 2207, …` and `47 = t⁸ + t⁻⁸`, for any such
  `t`, not only `φ`.
* **Fuller's jitterbug, up to similarity.** Proved in both directions for the symmetric screw motion: the triangle of
  octant `e` is the mirror image `diag(e)` of the `(+, +, +)` triangle, turned about and slid along its own 3-fold
  axis, hinged across the coordinate mirrors as in the cuboctahedron. So the claim "this family is Fuller's
  jitterbug up to similarity" is made, in that sense. Two caveats, stated in the docstrings and the receipt: (1) the
  converse is about the twelve vertices; on the branch where the triangles cross the centre plane
  (`60° < |θ| < 120°`, `t = y/x < 0`) the vertex set is still `|x| P(|t|)` but the hinged triangles are the other eight
  triangles of that point set. (2) The free hinged mechanism of eight rigid triangles, with no axes, has 6 internal
  infinitesimal motions at the cuboctahedron, icosahedron and octahedron (receipt (c3)); the jitterbug is the
  axis-constrained motion, not that mechanism. Without the mirror symmetry imposed, the axis-constrained screw motions
  are locally only the family (Jacobian rank 15 of 16 at 14 sampled states, 200 of 200 random starts on the family):
  numerical, not proved.
* **Wick.** For `t > 0` the twist is the boost of `RH.BoostRotation` at `q = t⁻²`, rapidity `η = −log t`: the circular
  cosine of the mirror pair `(0, 1, ±t)` is `tanh η` and its sine `sech η`; triangle neighbours have cosine
  `1/(2 cosh η)`. The 5-design condition is `sinh² η = 1/4`, i.e. `|η| = log φ`. At `t = φ⁻¹`, `log t = −log φ`, the
  rapidity `log φ` has `sinh = 1/2` (`euler_bridge`) and `tanh = 1/√5`, which is the circular cosine of every pair of
  neighbours of the folded icosahedron, `cos θ₅` (`GoldenWick`); neighbours meet at exactly `θ₅ = arccos(1/√5)`.

Cited, not proved:

* The sphere averages `⟨x^a y^b z^c⟩ = (a − 1)‼(b − 1)‼(c − 1)‼/(a + b + c + 1)‼` (even exponents) are the definition
  of `sphereMoment`; no sphere integral is computed in Lean. Designs by moments: Delsarte, Goethals, Seidel,
  "Spherical codes and designs", Geom. Dedicata 6 (1977). The anchors `octa_design`, `cube_design` check the
  definition against their table.
* That six equiangular lines in `ℝ³` are unique up to isometry, the icosahedron's diagonals (Haantjes 1948;
  Lemmens–Seidel 1973). `equiangular_iff` proves `P(φ^{±1})` has the property; calling it "the" icosahedron uses the
  citation (and `P(φ)` is the usual coordinates of the regular icosahedron by definition).
* §6 is a parallel, not a map. The general theory that puts codes and lattice shells on one design ladder is cited
  only: Assmus–Mattson, "New 5-designs", J. Combin. Theory 6 (1969) (the Golay octads as a 5-design come from it);
  Venkov, "Réseaux et designs sphériques" (2001), for the shells of extremal lattices as spherical designs. No map from
  the jitterbug to the codes is claimed; "3 → 5 is 8 → 24" is the side-by-side statement `design_ladder` only.

Identifications, not theorems: "Wick" for the reading of the twist as a boost (the identities are proved, the word is
a reading); "fold/unfold" for the passage from 3-design to 5-design.

## Not done

* The free hinged mechanism and the non-symmetric screw motions are only computed (receipt), not proved.
* The thesis's own Lean (`JitterbugTwist.lean`) was not used, per the rules.
* No shared file was edited. The script sits beside the older files of `compute/sage/jitterbug/` (`jb_core.py` and
  others, from the 2026-10-30 jitterbug receipt), which were not touched.
