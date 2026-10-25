import Framework.Substrate.Ch4.FCCPythagoras

/-!
# Ch4 §4.3.4 — Collective closure: light vs mass

## The object

The photon's closure count N_γ = lcm(n_c, Z_A²-1) = lcm(3, 143) = 429.
The electron's count N_e = σ₁·n_e = 4·107 = 428 = N_γ - 1.
Light is what closes; mass is what doesn't.

## Dependency graph

Imports `FCCPythagoras` (Z_A, n_c, σ₁, b, β₀).

## Thesis reference

Chapter 4 §4.3.4. Sage: `04_substrate/sage/10_collective_closure.sage`.
-/

namespace Framework.Substrate.Ch4

open Framework.Constants

-- Phase period = Z_A² - 1 = 143 = β₀ · 13
theorem phase_period : Z_A ^ 2 - 1 = 143 := by native_decide
theorem phase_factored : (143 : Nat) = β₀ * 13 := by native_decide

-- Color and phase periods are coprime
theorem coprime_3_143 : Nat.gcd n_c 143 = 1 := by native_decide

-- Photon closure
theorem photon_closure : Nat.lcm n_c 143 = 429 := by native_decide
theorem photon_factored : n_c * 143 = 429 := by native_decide

-- Electron: one cell short of closure
theorem electron_count : σ₁.toNat * 107 = 428 := by native_decide
theorem one_short : 429 - 428 = 1 := by native_decide

-- The cavity backbone
theorem cavity_144 : Z_A ^ 2 = 144 := by native_decide

end Framework.Substrate.Ch4
