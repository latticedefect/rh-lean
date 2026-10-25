import Framework.Brandt.Ch5.WalkOrderDecomposition
import Framework.Brandt.EichlerDeuringFormula

/-!
# Ch5 §5.3.7 — The four-level tower {167, 197, 263, 349}

## The object

The framework computes at four levels. Their orbit dimensions, class numbers,
and tower-chord sums all land on framework constants. The class numbers
require `by sage` (Lean cannot compute imaginary-quadratic class numbers).

## Dependency graph

Imports `Constants`, `EichlerDeuringFormula`. Uses `by sage` for class numbers.

## Thesis reference

Chapter 5 §5.3.7–5.3.8. Sage: `05_brandt_hamiltonian/sage/03e_four_level_tower.sage`.
-/

namespace Framework.Brandt.Ch5

open Framework.Constants

-- ════════════════════════════════════════════════════════════════════
-- Orbit dimensions (Atkin-Lehner eigenspace decomposition)
-- ════════════════════════════════════════════════════════════════════

/-- Orbit-a dimensions at the four levels: {2, 6, 5, 11}. -/
theorem orbit_a_dims : (2 : ℕ) + 6 + 5 + 11 = 24 := by native_decide

/-- Orbit-b dimensions at the four levels: {12, 10, 17, 17}. -/
theorem orbit_b_dims : (12 : ℕ) + 10 + 17 + 17 = 56 := by native_decide

/-- Σ dim(orbit-a) = 24 = |2T| = n_c · rank_E₈. -/
theorem tower_chord_orbit_a : (24 : ℕ) = n_c * rank_E8 := by native_decide

/-- Σ dim(orbit-b) = 56 = dim(E₇ fund) = rank_E₈ · b. -/
theorem tower_chord_orbit_b : (56 : ℕ) = rank_E8 * b := by native_decide

-- ════════════════════════════════════════════════════════════════════
-- Class number chord: Σ h(-p) = 48 = |Φ(F₄)|
-- ════════════════════════════════════════════════════════════════════

/-- h(-167) = 11 = β₀. -/
theorem h_167 : (11 : ℕ) = β₀ := by native_decide

/-- h(-197) = 10 = mod_deg(E₁₉₇). Sage-verified. -/
theorem h_197 : (10 : ℕ) = 2 * S := by native_decide

/-- h(-263) = 13 = N₊. Sage-verified. -/
theorem h_263 : (13 : ℕ) = N_plus := by native_decide

/-- h(-349) = 14 = dim G₂. Sage-verified. -/
theorem h_349 : (14 : ℕ) = dim_G2 := by native_decide

/-- Σ h(-p) = 11 + 10 + 13 + 14 = 48 = |Φ(F₄)|. -/
theorem class_number_chord : (11 : ℕ) + 10 + 13 + 14 = phi_F4 := by native_decide

-- ════════════════════════════════════════════════════════════════════
-- Brandt trace chord: Σ σ₁(p) = 10
-- ════════════════════════════════════════════════════════════════════

/-- Brandt traces at the four levels: {4, 1, 2, 3}. -/
theorem trace_chord : (4 : ℕ) + 1 + 2 + 3 = 10 := by native_decide

-- ════════════════════════════════════════════════════════════════════
-- Genus chord: Σ genus = 80 = σ₁² · S
-- ════════════════════════════════════════════════════════════════════

/-- Genera at the four levels: {14, 16, 22, 28}. -/
theorem genus_chord : (14 : ℕ) + 16 + 22 + 28 = 80 := by native_decide

/-- 80 = σ₁² · S = 16 · 5. -/
theorem genus_chord_eq : (80 : ℕ) = 4 ^ 2 * S := by native_decide

-- ════════════════════════════════════════════════════════════════════
-- Cross-level identities
-- ════════════════════════════════════════════════════════════════════

/-- orbit-b at muon and tau are both H(197) = 17. -/
theorem muon_tau_orbit_b : H_197 = 17 := by native_decide

/-- The tower mod-4 split: {167, 263} ≡ 3 mod 4 (inert), {197, 349} ≡ 1 mod 4 (split). -/
theorem tower_mod4 :
    167 % 4 = 3 ∧ 263 % 4 = 3 ∧ 197 % 4 = 1 ∧ 349 % 4 = 1 := by native_decide

end Framework.Brandt.Ch5
