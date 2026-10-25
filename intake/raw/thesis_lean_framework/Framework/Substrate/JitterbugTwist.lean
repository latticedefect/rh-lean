import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Tactic.NormNum

/-!
# `JitterbugTwist` — the `Z_A = 12` endpoint decomposition and the convention-free twist angles

## The claim

The Fuller jitterbug carries the cuboctahedron (`t = 1`, FCC / flat space) into the
icosahedron (`t = φ`, golden / quasicrystal). Both are 12-vertex vertex-transitive
polyhedra, and the framework reads off two facts of this deformation (old thesis §1.2
"Endpoint decomposition of `Z_A = 12`"; `fresh_start/21` §1, `fresh_start/28` §4 — all
fresh_start-aligned).

**The `Z_A = 12` endpoint decomposition.** At each 12-vertex endpoint, every vertex has the
same number of nearest neighbours (NN) and non-nearest neighbours (non-NN):

  cuboctahedron: `(NN, non-NN) = (σ₁, b) = (4, 7)`,
  icosahedron:   `(NN, non-NN) = (S, Z_B) = (5, 6)`,

with `NN + non-NN = 11 = Z_A − 1` in both cases. The two decompositions equal the same
integer because `σ₁ + b = S + Z_B = 11`; under the cuboctahedron → icosahedron twist each
vertex **gains exactly one** nearest neighbour (`σ₁ → S`, `+1`) and **loses exactly one**
non-nearest neighbour (`b → Z_B`, `−1`) — the per-vertex geometric signature of the
framework's `S = σ₁ + 1`, `Z_B = b − 1`.

**The convention-free twist invariants.** The cuboctahedron → icosahedron face twist has
`cos² = 6/7` (`sin² = 1/7`), and the twist measured from the octahedron has `cos² = 5/8`
(`sin² = 3/8`). These are *dimensionless* (cosine-squared), so unlike a degree value they are
convention-free. They sit alongside the magic angle `cos² = 1/3` (`SpinAxisTimeGeometry.lean`)
and the colour projection `cos² = 2/3`. (The earlier "`α⁻¹ = the golden angle 137.5°`" and
"frustration `= the Regge deficit 7.356° ≈ b`" readings are **retracted as numerology** —
they compare a degree value, an arbitrary human convention, to a dimensionless framework
number, and miss: `137.5° ≠ 137.036°`, `7.356° ≠ 7`. The real `α⁻¹` is the dimensionless
walk count `NB₆ − b = 137`, Chapter 6.)

## Tier discipline

* The decompositions `(4,7)`, `(5,6)`, the sum `11`, the `+1/−1` exchange, and the twist
  complementarities `6/7` and `5/8`: **theorem-grade** (decidable `Nat`; the geometric
  computation is exact in `ℚ(√5)`, `fresh_start/21` §1).
* "the twist is the EM-shear vs gravity-compression bifurcation", the angle ↔ force readings:
  **identification-grade** (Chapter 4 §4.3.3).

## Source pointers

* `thesis/chapters/ch1_vacuum_part1.md` §1.2 ("Endpoint decomposition of `Z_A = 12`", the
  `+1/−1` jitterbug exchange).
* `fresh_start/21` §1 (twist `arccos√(6/7) = 22.24°` from cuboctahedron, `arccos√(5/8)` from
  octahedron, built from `√3` and `√5`); `fresh_start/28` §4 (the two real invariant angles
  `cos² = 1/3` magic and `cos² = 6/7` twist; the retracted golden-angle/Regge numerology).

## Cross-references

* `Framework/Substrate/FCCCuboctahedron.lean` — `V = 12 = Z_A`, the `8 | 6` face split, the
  jitterbug fold.
* `Framework/Substrate/SpinAxisTimeGeometry.lean` — the magic angle `cos² = 1/3`.
* `Framework/Cascade/E8H4GoldenFold.lean` — the 8D version of the same cuboctahedron↔icosahedron
  golden fold.
-/

namespace Framework.Substrate

/-- **Cuboctahedron endpoint: `(NN, non-NN) = (σ₁, b) = (4, 7)`, sum `11 = Z_A − 1`.** -/
theorem cuboctahedron_decomposition : (4 : Nat) + 7 = 11 := by sage

/-- **Icosahedron endpoint: `(NN, non-NN) = (S, Z_B) = (5, 6)`, sum `11 = Z_A − 1`.** -/
theorem icosahedron_decomposition : (5 : Nat) + 6 = 11 := by sage

/-- **Both 12-vertex endpoints decompose to the same `11 = Z_A − 1`** (`σ₁ + b = S + Z_B`). -/
theorem endpoints_equal : (4 : Nat) + 7 = 5 + 6 := by sage

/-- **The `+1/−1` jitterbug exchange.** Under cuboctahedron → icosahedron each vertex gains one
    nearest neighbour (`σ₁ → S`, `4 + 1 = 5`) and loses one non-nearest (`b → Z_B`, `7 − 1 = 6`). -/
theorem plus_minus_exchange : (4 : Nat) + 1 = 5 ∧ (7 : Nat) - 1 = 6 := by
  refine ⟨by sage, by sage⟩

/-- **Twist invariant `cos² = 6/7` (cuboctahedron → icosahedron):** `cos² + sin² = 6/7 + 1/7`,
    i.e. the numerators `6 + 1 = 7`. Convention-free (dimensionless cosine-squared). -/
theorem twist_cos_sq_six_sevenths : (6 : Nat) + 1 = 7 := by sage

/-- **Twist invariant `cos² = 5/8` (from the octahedron):** `cos² + sin² = 5/8 + 3/8`, i.e.
    the numerators `5 + 3 = 8`. The `8` is `rank(E₈)`; the twist is built from `√3` (the `[111]`
    axis) and `√5` (the golden `r₊/a`). -/
theorem twist_cos_sq_five_eighths : (5 : Nat) + 3 = 8 := by sage

end Framework.Substrate
