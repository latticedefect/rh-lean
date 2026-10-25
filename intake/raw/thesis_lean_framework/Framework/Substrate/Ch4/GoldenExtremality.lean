import Framework.Bedrock.Constants
import Mathlib.Tactic.NormNum

/-!
# Ch4 §4.1.2 — The 8D Kerr cell: golden extremality

## The object

A `KerrCell` at dimension `d` has extremality discriminant `D(d) = d - 3`.
The extremality ratio is `r₊/a = 1/√D`. The discriminant equals 5 (golden)
uniquely at `d = 8` among the cascade dimensions.

## Dependency graph

ROOT of the Ch4 theorem graph. Imports only `Constants`.
All other Ch4 files import this one.

## Thesis reference

Chapter 4 §4.1.2. Sage: `04_substrate/sage/01_extremality_golden.sage`.
-/

namespace Framework.Substrate.Ch4

open Framework.Constants

/-- The extremality discriminant of a `d`-dimensional equal-spin Myers-Perry BH. -/
def extremalityDisc (d : Nat) : Nat := d - 3

/-- The spin count (independent rotation planes) at dimension `d`. -/
def spinCount (d : Nat) : Nat := (d - 2) / 2

-- ════════════════════════════════════════════════════════════════════
-- The golden forcing: D(8) = 5 uniquely
-- ════════════════════════════════════════════════════════════════════

theorem golden_unique :
    extremalityDisc 8 = 5 ∧
    extremalityDisc 5 ≠ 5 ∧
    extremalityDisc 16 ≠ 5 ∧
    extremalityDisc 24 ≠ 5 ∧
    extremalityDisc 32 ≠ 5 := by
  unfold extremalityDisc; native_decide

theorem golden_disc_eq_S : extremalityDisc 8 = S := by
  unfold extremalityDisc; native_decide

theorem d5_disc_eq_q : extremalityDisc 5 = 2 := by
  unfold extremalityDisc; native_decide

-- ════════════════════════════════════════════════════════════════════
-- The spin tower: {3, 7, 11, 15} at d = 8k
-- ════════════════════════════════════════════════════════════════════

theorem spin_d8  : spinCount 8  = n_c     := by unfold spinCount; native_decide
theorem spin_d16 : spinCount 16 = b       := by unfold spinCount; native_decide
theorem spin_d24 : spinCount 24 = β₀      := by unfold spinCount; native_decide
theorem spin_d32 : spinCount 32 = n_c * S := by unfold spinCount; native_decide

-- Vertex = spin + 1 at each cascade rung
theorem vertex_spin_d8  : 8  / 2 = spinCount 8  + 1 := by unfold spinCount; native_decide
theorem vertex_spin_d16 : 16 / 2 = spinCount 16 + 1 := by unfold spinCount; native_decide
theorem vertex_spin_d24 : 24 / 2 = spinCount 24 + 1 := by unfold spinCount; native_decide

-- ════════════════════════════════════════════════════════════════════
-- The α⁻¹ backbone
-- ════════════════════════════════════════════════════════════════════

/-- The backbone of α⁻¹: cavity minus frustration. Connects the 8D rung
    (Z_A² = 144) to the 16D rung (b = 7). -/
theorem alpha_backbone : Z_A ^ 2 - b = 137 := by native_decide

end Framework.Substrate.Ch4
