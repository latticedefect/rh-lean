# A Wilson action on the Hurwitz lattice, and its crossing weight

Tom 2026-11-11: "Hurwitz Wilson action".

## What the file proves

`HurwitzWilson.lean`, compiled by `test.sh` at the pin against the Yang–Mills cluster built by
`../ym_positivity/build_ym_cluster.sh` (`HurwitzWilson.out`: no errors, no warnings, 10 axiom lines, each a subset of
`[propext, Classical.choice, Quot.sound]`). Namespace `RH.HurwitzWilson`.

The Hurwitz lattice in doubled coordinates, `{y ∈ ℤ⁴ : all yᵢ of one parity}` (it contains `2ℤ⁴`, the doubled
`ℤ⁴` of the Yang–Mills submission); links `y → y + u` for the 24 units `u = ±2eᵢ, (±1, ±1, ±1, ±1)`; plaquettes the
triangles `{y, y + u, y + w}`; the Wilson term `1 − Re Tr U_△ / m`.

| statement | what it says (proof) |
|---|---|
| `units_norm`, `units_nodup`, `units_length` | 24 distinct units, `|u|² = 4` (`decide`) |
| `tri_iff` | `w − u` is a unit iff `⟨u, w⟩ = 2`: the triangles (`decide`) |
| `tri_partners` | each unit has 8 triangle partners, so 32 triangles at a site (`decide`) |
| `θ_units`, `θ_dot` | the reflection `θ y = (−y₁, y₂, y₃, y₄)` permutes the units and keeps `⟨·,·⟩` |
| `no_plane_triangle` | no triangle lies in the plane `y₁ = 0` |
| `crossing_link_partners` | the link `2e₁` lies in exactly the 8 triangles with third vertex `(1, ±1, ±1, ±1)` |
| **`crossing_classification`** | every triangle with vertices on both sides of `y₁ = 0` has one vertex on the plane and two at `y₁ = ∓1` differing by `2e₁` (mirror images under `θ`) (`decide` for `|y₁| ≤ 2`, `omega` beyond) |
| `triangle_trace_gauge` | the trace of a triangle's holonomy is gauge invariant |
| `overlap_nnKernel` | `Re Tr(A B†)` is a positive kernel (`YM.Analysis.NNKernel`); the submission's own version, `YM.Slice.overlap`, is private, so it is re-proved |
| **`crossing_boltzmann_nnKernel`** | for `β ≥ 0` and any finite set of crossing triangles, `(b, b') ↦ exp(−β Σ_t (1 − Re Tr((b'_t)† b_t)/m))` is an `NNKernel` |

## How it fits the reflection-positivity argument

The geometry says the crossing part of the Wilson action is a sum over the links `x → θx` (`x₁ = −1`, odd sites), each
in 8 triangles `{x, θx, z}` with `z` on the plane; these links form a matching, so a gauge transformation on the
positive side sets them to `1`. Then a crossing triangle's holonomy is `(θb)† b`, `b = U_{θx → z}` on the positive
side and `θb = U_{x → z}` its mirror, and `crossing_boltzmann_nnKernel` is the positivity of the crossing weight: the
step the submission's `YM.Slice.reflected_positive` rests on (its `overlap`, `positive_weight`). On `ℤ⁴` the
submission's crossing plaquettes are squares with two crossing links; on the Hurwitz lattice they are triangles with
one crossing link and one vertex on the plane.

## Not done

The measure-level statement: the product Haar measure on a finite Hurwitz torus, the gauge fixing as an identity of
integrals for gauge-invariant observables, the treatment of the in-plane links (fixed by `θ`) by conditioning, and the
integration against positive-half observables (the submission's `YM/Analysis/MomentPD.lean` `NNKernel.integrated` and
`YM/Slice/Reflection.lean`). Nothing about a continuum limit or a gap. Not frozen; filed in `dag/backlog.tsv`.

## In the tree (2026-12-16)

`HurwitzWilson.lean` moved raw: `Vendor/Whole/Nov11/HurwitzWilson/HurwitzWilson.lean`, on `Vendor.Whole.Nov11.YangmillsYm.Nonnegative`. Axioms: `Axioms.lean` → `axioms.out`. Record: `intake/raw/plans_move_2026-12-16/` (Tom: "yeah move evreything into the tree all the good stuff is sitting in intake").
