import Framework.Substrate.Ch4.GoldenExtremality
import Framework.Substrate.Ch4.FCCPythagoras

/-!
# Ch4 §4.4.2 — Isometry enhancement and McKay correspondence

## The object

At each cascade rung, the equal-spin isometry enhancement gives U(n) with
dim SU(n) = n²-1. At n ∈ {3,7,11} (the spin tower), this produces
{8, 48, 120} = {rank E₈, |2O|, |2I|} — the McKay correspondence.

## Dependency graph

Imports `GoldenExtremality` (spin tower) and `FCCPythagoras` (constants).

## Thesis reference

Chapter 4 §4.4.2. Sage: `04_substrate/sage/09_tower_isometry_mckay.sage`.
-/

namespace Framework.Substrate.Ch4

open Framework.Constants

-- dim SU(n) = n²-1 at each cascade rung
theorem dim_SU_at_nc   : n_c ^ 2 - 1 = rank_E8 := by native_decide  -- 8
theorem dim_SU_at_b    : b ^ 2 - 1 = 48        := by native_decide  -- |Φ(F₄)| = |2O|
theorem dim_SU_at_beta0 : β₀ ^ 2 - 1 = 120     := by native_decide  -- |2I|

-- Full horizon SU(n+1) adjoint at each rung
theorem adj_SU4  : (n_c + 1) ^ 2 - 1 = H_167  := by native_decide  -- 15
theorem adj_SU8  : (b + 1) ^ 2 - 1 = 63       := by native_decide  -- 9·7
theorem adj_SU12 : (β₀ + 1) ^ 2 - 1 = 143     := by native_decide  -- 11·13

-- SU(4) branching under U(3): 15 = 1 + 14
theorem su4_branching : 1 + 14 = H_167 := by native_decide
theorem dim_G2_eq_2b : (14 : Nat) = 2 * b := by native_decide

-- Kissing numbers factor through framework constants
theorem leech_kissing : (196560 : Nat) = roots_E8 * b * 9 * 13 := by native_decide
theorem barnes_wall : (4320 : Nat) = roots_E8 * 18 := by native_decide
theorem h_E7 : Z_A + Z_B = 18 := by native_decide

-- Class-number chord
theorem class_chord_48 : 11 + 10 + 13 + 14 = 48 := by native_decide

-- Leech-over-E₈ multiplier
theorem leech_multiplier : 196560 / roots_E8 = 819 := by native_decide
theorem multiplier_factors : (819 : Nat) = b * 9 * 13 := by native_decide

end Framework.Substrate.Ch4
