import Framework.Brandt.BrandtMatrix167
import Framework.Brandt.Ch5.WalkOrderDecomposition
import Mathlib.Tactic.NormNum

/-!
# Ch5 §5.5 — The Hamiltonian H = 3I − B₂(167) and the mass gap

## The object

The framework's Hamiltonian is `H = 3I − B₂(167)`, where the shift 3
is the Perron eigenvalue (photon mode). The mass gap `Δ = (√q − 1)²`
is guaranteed positive by the Ramanujan-Deligne bound `|λ_cusp| ≤ 2√q`.

This file defines H on the concrete matrix and proves the integer-level
gap formula `(q+1)² > 4q` at framework primes, which is the integer
skeleton of the Ramanujan mass gap.

## Dependency graph

Imports `BrandtMatrix167` (for B167). Feeds into the spectral reading
of Chapters 6–10 (α derivation, mass spectrum, gauge couplings).

## Thesis reference

Chapter 5 §5.5.1–5.5.2. Sage: `05_brandt_hamiltonian/sage/05_hamiltonian_gap_ihara.sage`.
-/

namespace Framework.Brandt.Ch5

open Matrix Framework.Brandt Framework.Constants

-- ════════════════════════════════════════════════════════════════════
-- The Hamiltonian H = 3I − B₂(167)
-- ════════════════════════════════════════════════════════════════════

/-- The framework's Hamiltonian: `H = 3I − B₂(167)`. The photon mode
    (constant eigenvector, eigenvalue 3) maps to energy 0; matter modes
    have energy `3 − λ > 0` by Ramanujan. -/
def H167 : Matrix (Fin 15) (Fin 15) ℤ :=
  3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - B167

/-- The photon has zero energy: H · (1,...,1) = 0. -/
theorem photon_zero_energy :
    H167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (0 : ℤ)) := by
  unfold H167; native_decide

-- ════════════════════════════════════════════════════════════════════
-- Integer mass-gap formula: (q+1)² > 4q
-- ════════════════════════════════════════════════════════════════════

/-- The integer skeleton of the Ramanujan mass gap:
    `(q+1)² > 4q` for any `q ≥ 2`. This is equivalent to `(√q − 1)² > 0`,
    the statement that the mass gap is strictly positive. -/
theorem gap_positive (q : ℕ) (hq : q ≥ 2) : (q + 1) ^ 2 > 4 * q := by
  nlinarith

/-- The gap formula at each framework prime q ∈ {2, 3, 5, 7, 11, 13}. -/
theorem gap_at_framework_primes :
    (2 + 1) ^ 2 > 4 * 2 ∧
    (3 + 1) ^ 2 > 4 * 3 ∧
    (5 + 1) ^ 2 > 4 * 5 ∧
    (7 + 1) ^ 2 > 4 * 7 ∧
    (11 + 1) ^ 2 > 4 * 11 ∧
    (13 + 1) ^ 2 > 4 * 13 := by native_decide

-- ════════════════════════════════════════════════════════════════════
-- The Ihara pole count = 14 = dim G₂
-- ════════════════════════════════════════════════════════════════════

/-- The number of cuspidal poles = H(167) − 1 = 14 = dim G₂.
    Each cuspidal eigenvalue gives a conjugate pair of Ihara poles on
    |u| = 1/√2, so 14 cuspidal modes → 28 Ihara poles total. -/
theorem cuspidal_count : H_167 - 1 = dim_G2 := by native_decide

/-- 28 = 2 · dim G₂ = total Ihara poles (conjugate pairs). -/
theorem ihara_pole_count : 2 * dim_G2 = 28 := by native_decide

/-- 28 = dim SO(8) — the triality dimension. -/
theorem ihara_poles_eq_dimSO8 : 2 * dim_G2 = 4 * b := by native_decide

-- ════════════════════════════════════════════════════════════════════
-- The α⁻¹ backbone (re-export from BrandtMatrix167)
-- ════════════════════════════════════════════════════════════════════

/-- α⁻¹ = NB₆ − b = 144 − 7 = 137.
    Already proved in BrandtMatrix167; re-exported here for the
    Hamiltonian context (the cavity's coherent-echo leak rate). -/
theorem alpha_inv_backbone : NB₆ - (b : ℤ) = 137 := by native_decide

end Framework.Brandt.Ch5
