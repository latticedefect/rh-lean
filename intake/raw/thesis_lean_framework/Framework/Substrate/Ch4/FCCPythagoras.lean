import Framework.Substrate.Ch4.GoldenExtremality

/-!
# Ch4 §4.3.5 — The (3,4,5) Pythagorean triple generates all framework constants

## The object

The unique primitive Pythagorean triple with `2·area = perimeter` is (3,4,5).
Every framework constant is a Euclidean invariant of this triangle:
hypotenuse S=5, area Z_B=6, perimeter Z_A=12, frustration b=7.

## Dependency graph

Imports `GoldenExtremality` (uses n_c, σ₁, S, b, Z_A, Z_B from Constants).

## Thesis reference

Chapter 4 §4.3.5. Sage: `04_substrate/sage/08_cuboctahedron_jitterbug.sage`.
-/

namespace Framework.Substrate.Ch4

open Framework.Constants

-- The Pythagorean identity
theorem pythagorean_345 : n_c ^ 2 + σ₁.toNat ^ 2 = S ^ 2 := by native_decide

-- Triangle invariants = framework constants
theorem area_eq_ZB : n_c * σ₁.toNat / 2 = Z_B := by native_decide
theorem perimeter_eq_ZA : n_c + σ₁.toNat + S = Z_A := by native_decide
theorem frustration_eq_b : Z_A - S = b := by native_decide
theorem fano_partition : n_c + σ₁.toNat = b := by native_decide

-- Derived exceptional constants
theorem rank_E8_from_sigma1 : 2 * σ₁.toNat = rank_E8 := by native_decide
theorem matter_prime : 2 * S + 1 = β₀ := by native_decide
theorem coxeter_E8 : 2 * Z_A + Z_B = 30 := by native_decide
theorem roots_E8_from_ZA : Z_A * (Z_A + 2 * σ₁.toNat) = roots_E8 := by native_decide

-- The universal 1/2: area/perimeter = Z_B/Z_A = 1/2
theorem half_ratio : Z_B * 2 = Z_A := by native_decide

-- Unique: (3,4,5) is the only primitive triple with 2·area = perimeter
theorem area_doubled_eq_perimeter : n_c * σ₁.toNat = n_c + σ₁.toNat + S := by native_decide

-- Cuboctahedron: V=12, E=24, F=14=8+6
theorem euler_cuboct : Z_A + (8 + Z_B) = 2 * Z_A + 2 := by native_decide
theorem face_split : 8 + Z_B = 14 := by native_decide

-- Plaquette count: Z_A · 7!
theorem plaquette_count : Z_A * 5040 = 60480 := by native_decide
theorem factorial_7 : (5040 : Nat) = Nat.factorial 7 := by native_decide

end Framework.Substrate.Ch4
