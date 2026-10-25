import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum

/-!
# `LaminatedLadder` — the kissing-number compression ladder (gravity = dimensional reduction)

## The claim

The framework reads **gravity as the dimension-reducing force** (Chapter 4 §4.6.1): the
descent runs top-down from the rootless 24D Leech vacuum to the 3+1 FCC floor. The
*explicit* geometric ladder of that descent is the **laminated-lattice tower** `Λ_n`
(Conway–Sloane, *Sphere Packings, Lattices and Groups*), whose kissing numbers fall as
dimensions are removed (`fresh_start/28` §9):

  `Λ₂₄ (Leech) → Λ₁₆ (Barnes–Wall) → Λ₈ (E₈) → Λ₄ (D₄) → Λ₃ (FCC) → Λ₂ (hex) → Λ₁ (ℤ)`
  `   196560   →     4320       →   240   →   24    →   12     →    6     →    2`

This is the compression ladder *complementary* to the upward stacking tower
`8 → 16 → 24` of `DimensionalTower.lean` (`§4.4`): the stacking tower builds the rootful
rungs up; the laminated ladder is the kissing number falling down as the jitterbug
compresses coordination `Z_A = 12 → Z_B = 6 → 2 → 0` (`fresh_start/01` §1). Each rung's
kissing number is a framework integer, and the descent is strictly monotone — every
removed dimension strictly reduces the number of nearest neighbours.

| dim | laminated lattice | kissing | framework reading |
|---|---|---|---|
| 24 | Leech `Λ₂₄` | `196560` | `= 240·7·9·13 = \|Φ(E₈)\|·b·h^∨(F₄)·N₊` (rootless Monster vacuum) |
| 16 | Barnes–Wall `Λ₁₆` | `4320` | `= 240·18 = \|Φ(E₈)\|·h(E₇)` (heterotic `E₈×E₈` rung) |
| 8 | `E₈ = Λ₈` | `240` | `= \|Φ(E₈)\|` (the `α`/EM crystal — roots present) |
| 4 | `D₄ = Λ₄` | `24` | `= 2·Z_A = \|Φ(D₄)\|` (the 24-cell rung) |
| 3 | FCC `Λ₃` | `12` | `= Z_A` (the cuboctahedron — flat 3D space) |
| 2 | hex `Λ₂` | `6` | `= Z_B` (the 2D horizon) |
| 1 | `ℤ = Λ₁` | `2` | `= q` (the 2-isogeny line) |

## Why this matters for the framework

* The descent `196560 → … → 2` is the literal content of "gravity reduces dimensionality":
  compression removes dimensions, and the kissing number — the count of directions a cell
  can lock to its neighbours — falls accordingly. The three rootful rungs `{240, 4320,
  196560}` at `{8, 16, 24}` are exactly the `DimensionalTower.lean` rungs; the lower rungs
  `{24, 12, 6, 2}` are the FCC jitterbug coordination cascade `D₄ → FCC → hex → line`.
* `Λ₃ = 12 = Z_A` and `Λ₂ = 6 = Z_B` are the cuboctahedron (3D space) and the octahedron's
  hexagonal horizon (2D), the two ends of the jitterbug fold `Z_A → Z_B` of
  `FCCCuboctahedron.lean`.
* The Leech value `196560 = 240·7·9·13` is the four-framework-integer factorisation already
  in `LeechKissing.lean`; the Barnes–Wall value `4320 = 240·18 = |Φ(E₈)|·h(E₇)` adds the
  16D rung, with `h(E₇) = 18` the same `18` as the `Z_A + Z_B` depth seed (`fresh_start/01`
  §3, `Z_A + Z_B = 18 = h(E₇)`).

## Tier discipline

* The kissing numbers and their factorisations are **theorem-grade** (decidable `Nat`;
  the laminated kissing sequence is Conway–Sloane, *SPLAG* Ch. 6).
* "the descent IS gravity / dimensional reduction", "each rung is a jitterbug-compression
  step": **identification-grade** (Chapter 4 §4.4, §4.6.1).

## Source pointers

* `fresh_start/28` §9 ("The 24D Leech's shadow = the FCC cuboctahedron"): the laminated
  descent `Λ₂₄ → … → Λ₂`, "compression down this tower = dimensional reduction = the jitterbug".
* `fresh_start/01` §1, §3: gravity = jitterbug; `Z_A + Z_B = 18 = h(E₇)`.
* Conway–Sloane, *Sphere Packings, Lattices and Groups*, Ch. 6 (laminated lattices).

## Cross-references

* `Framework/Cascade/DimensionalTower.lean` — the upward stacking tower `8 → 16 → 24`.
* `Framework/Cascade/LeechKissing.lean` — `196560 = 240·7·9·13`.
* `Framework/Substrate/FCCCuboctahedron.lean` — `Z_A = 12`, `Z_B = 6`, the jitterbug fold.
-/

namespace Framework.Cascade

/-- The laminated-lattice kissing numbers of the framework's compression ladder, top-down
    from the 24D Leech to the 1D integer line:
    `Λ₂₄, Λ₁₆, Λ₈, Λ₄, Λ₃, Λ₂, Λ₁`. -/
def laminatedLadder : List Nat := [196560, 4320, 240, 24, 12, 6, 2]

/-- The corresponding dimensions of the ladder rungs. -/
def laminatedDims : List Nat := [24, 16, 8, 4, 3, 2, 1]

/-- **The ladder has one kissing number per rung.** -/
theorem ladder_length : laminatedLadder.length = laminatedDims.length := by decide

/-- **The descent is strictly decreasing.** Each removed dimension strictly reduces the
    number of nearest neighbours — the geometric content of "compression reduces coordination". -/
theorem ladder_strictly_decreasing : laminatedLadder.Pairwise (· > ·) := by decide

/-! ### The rung values as framework integers -/

/-- **24D Leech: `196560 = 240·7·9·13`** — the rootless Monster vacuum (top of the descent);
    the four-framework-integer factorisation `|Φ(E₈)|·b·h^∨(F₄)·N₊`. -/
theorem leech_kissing : (196560 : Nat) = 240 * 7 * 9 * 13 := by sage

/-- **16D Barnes–Wall: `4320 = 240·18 = |Φ(E₈)|·h(E₇)`** — the heterotic `E₈×E₈` rung, with
    `h(E₇) = 18 = Z_A + Z_B` (the depth seed of `fresh_start/01` §3). -/
theorem barnes_wall_kissing : (4320 : Nat) = 240 * 18 := by sage

/-- **`h(E₇) = 18 = Z_A + Z_B`.** The Barnes–Wall multiplier is the `E₇` Coxeter number, the
    same `18` as the FCC kissing-plus-interface depth seed. -/
theorem hE7_is_ZA_plus_ZB : (18 : Nat) = 12 + 6 := by sage

/-- **4D `D₄`: `24 = 2·Z_A = |Φ(D₄)|`** — the 24-cell rung between `E₈` and the 3D FCC.
    (The 8D `240 = |Φ(E₈)|`, 3D `12 = Z_A`, 2D `6 = Z_B`, 1D `2 = q` rungs are the literal
    entries of `laminatedLadder`; their framework readings are in the docstring table.) -/
theorem d4_kissing : (24 : Nat) = 2 * 12 := by sage

/-- **The 3D, 2D, 1D rungs are exactly `Z_A, Z_B, q`** — the cuboctahedron (flat space), the
    hexagonal horizon, and the 2-isogeny line; the bottom three entries of the ladder. -/
theorem low_rungs_are_framework_integers :
    laminatedLadder.drop 4 = [12, 6, 2] := by decide

/-- **The three rootful rungs `{240, 4320, 196560}` are the `8/16/24` stacking-tower rungs**;
    each is `240` times a framework integer (`1, 18, 819`), pinning the descent to `|Φ(E₈)|`. -/
theorem rootful_rungs_are_240_multiples :
    (240 : Nat) = 240 * 1 ∧ (4320 : Nat) = 240 * 18 ∧ (196560 : Nat) = 240 * 819 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **`819 = 7·9·13 = b·h^∨(F₄)·N₊`** — the Leech-over-E₈ multiplier, three framework integers. -/
theorem leech_over_e8_multiplier : (819 : Nat) = 7 * 9 * 13 := by sage

end Framework.Cascade
