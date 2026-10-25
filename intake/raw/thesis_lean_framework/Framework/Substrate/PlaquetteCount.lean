import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Factorial.Basic

/-!
# `PlaquetteCount` — `60480 = Z_A · 7! = 12 · 5040` E₈ matter unit count

## The claim

The number of **E₈ A₂-triangle plaquettes** (= ordered triples of E₈ roots
with pairwise inner product +1) is

  `60480 = Z_A · 7! = 12 · 5040`

This is the count of **matter units** in E₈ — each plaquette is a regular
tetrahedron of side √2, equivalently three roots of E₈ + the origin
forming a Platonic 3-simplex.

## Why this matters for the framework

This is the **matter-unit cardinality** of E₈, factoring cleanly as the
FCC kissing number times 7-factorial. From `fresh_start/51` §1.2 (line 54
of source):

> The plaquette is the E₈ A₂ triangle: three roots with pairwise inner
> product +1. There are `60480 = Z_A · 7! = 12 · 5040` of them in E₈.
> With the origin included, the plaquette is a regular tetrahedron — all
> six pairwise edges √2, the platonic 3-simplex.
>
> So **1 plaquette = 3 roots = 3 Kerr black holes = 1 matter unit**, and
> its collective spin² is exactly **Z_A = 12** (verified 5400/5400). The
> matter unit is a platonic solid; what we observe ("the triangle") is
> its 2D shadow.

The factorization `Z_A · 7!`:

  - **Z_A = 12** = the FCC kissing number = the cuboctahedron vertex count
    (see `Framework/Substrate/FCCCuboctahedron.lean`)
  - **7! = 5040** = factorial of `b = 7` = framework reading of the Fano
    frustration count as a permutation group order

The framework reads this as: **the matter unit count is the kissing
number times the b-permutation factorial** — `12 · 7!`. The factor of 12
counts the kissing-neighbour direction set; the factor `7!` counts the
permutations of the Fano frustration data.

## The plaquette as matter unit

From `fresh_start/51` §1.2:

> `1 plaquette = 3 roots = 3 Kerr black holes = 1 matter unit`, and its
> collective spin² is exactly `Z_A = 12` (verified 5400/5400). The matter
> unit is a Platonic solid; what we observe ("the triangle") is its 2D
> shadow.

**This is identification-grade**: the framework reads the E₈ A₂-plaquette
(a discrete-arithmetic object) as a matter unit (a physical object).
60480 plaquettes per E₈ = many matter units per "cell."

The "city has many bricks" reading (from the source): "1 E₈" and "1
plaquette" are NOT the same scale. E₈ contains 60480 plaquette-bricks.

## Tier discipline

- `60480 = 12 · 5040` and `7! = 5040` as integer identities:
  **theorem-grade** (trivially decidable; this file's `by sage`).
- `Z_A = 12`: **theorem-grade** (the FCC kissing number = the
  cuboctahedron vertex count, classical).
- The plaquette count `60480` for E₈ A₂-triangles: **theorem-grade** via
  E₈ root system combinatorics; Sage-verified per script 214
  (`fresh_derivation/25_kerr_primon/214_file51_mechanism_verifications.sage`).
- "Plaquette IS a matter unit, the tetrahedron is the 3D matter shape,
  the triangle is its 2D shadow": **identification-grade**.

## Source pointers

- `fresh_start/51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` §1.2
  line 54 — plaquette as matter unit; 60480 count.
- Master brief `thesis_final/scratch/_global/fresh_start_51_spine_brief.md`
  §1.2 — `view:matter-unit-as-tetrahedron-not-triangle`.
- `fresh_derivation/25_kerr_primon/214_file51_mechanism_verifications.sage`
  — Sage verification of `Z_A · 7! = 60480`.
- Standard E₈ root system combinatorics.

## Cross-references

- `Framework/Cascade/DimensionalTower.lean` — `Z_A = 12` (the kissing
  number = the d = 24 vertex count).
- `Framework/Substrate/FCCCuboctahedron.lean` — the cuboctahedron with
  `V = 12 = Z_A` vertices.
- `Framework/Substrate/FanoOctonion.lean` — `b = 7` (Fano line count;
  this file's `7!` connection).
- `Framework/Cascade/ElserSloaneShells.lean` — `Z_A² = 144` (central
  shell, same kissing number squared).

## Open follow-up

- `Framework/Substrate/PlaquetteIsTetrahedron.lean` — the A₂-triangle +
  origin forms a regular tetrahedron of side √2 (Platonic 3-simplex);
  the 2D triangle is the shadow.
- `Framework/Substrate/PlaquetteSpinSum.lean` — collective spin² = `Z_A
  = 12` per plaquette (verified 5400/5400 in the Sage script).
-/

namespace Framework.Substrate

/-- `Z_A = 12`, the FCC kissing number (also the cuboctahedron vertex
    count, the d = 24 Kerr vertex count, and `dim SU(3) + 4 = 8 + 4 = 12
    = rank E₈ + 4`). -/
abbrev plaquette_Z_A : Nat := 12

/-- `7! = 5040`, factorial of the Fano line count. -/
abbrev sevenFactorial : Nat := 5040

/-- The E₈ A₂-plaquette count = `60480`. Each plaquette is three E₈ roots
    with pairwise inner product +1; with origin, a regular tetrahedron of
    side √2; collective spin² = Z_A; **1 matter unit**. -/
abbrev plaquetteCount : Nat := 60480

/-- **7! = 5040** — the factorial of the Fano line count `b = 7`. -/
theorem seven_factorial : (7 : Nat).factorial = sevenFactorial := by sage

/-- **The plaquette count factorization** — `60480 = Z_A · 7! = 12 · 5040`. -/
theorem plaquette_count_factorization :
    plaquetteCount = plaquette_Z_A * sevenFactorial := by sage

/-- Alternative factorization: `60480 = 12 · (1 · 2 · 3 · 4 · 5 · 6 · 7)
    = 12 · 5040`. -/
theorem plaquette_count_via_factorial :
    plaquetteCount = plaquette_Z_A * (7 : Nat).factorial := by sage

/-- The plaquette count is divisible by Z_A (= 12, kissing-direction count). -/
theorem plaquette_count_div_Z_A : plaquetteCount % plaquette_Z_A = 0 := by sage

/-- The plaquette count divided by Z_A equals 7! — equivalently, the
    "per-direction" plaquette count is exactly 7!, the framework's
    permutation factorial. -/
theorem plaquette_per_kissing_direction :
    plaquetteCount / plaquette_Z_A = sevenFactorial := by sage

end Framework.Substrate
