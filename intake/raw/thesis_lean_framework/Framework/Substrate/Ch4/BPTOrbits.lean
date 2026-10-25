import Framework.Substrate.Ch4.GoldenExtremality

/-!
# Ch4 §4.1.5 — BPT orbit structure

## The object

At extremal Kerr (a = M), there are four distinct orbit radii {1, 2, 4, 9}.
Each radius and orbital frequency is a framework constant. The Kepler exponent
3/2 preserves the integer character.

## Dependency graph

Imports `GoldenExtremality` (d = 8 forcing, framework constants).

## Thesis reference

Chapter 4 §4.1.5. Sage: `04_substrate/sage/05_bpt_orbit_radii.sage`.
-/

namespace Framework.Substrate.Ch4

open Framework.Constants

-- BPT radii as framework constants
theorem bpt_r4_eq_sigma1 : (4 : Nat) = σ₁.toNat := by native_decide
theorem bpt_r9_eq_nc_sq  : (9 : Nat) = n_c ^ 2   := by native_decide

-- Gap between retrograde ISCO and horizon = rank E₈
theorem orbit_gap : 9 - 1 = rank_E8 := by native_decide

-- Kepler 3/2 preserves integers (proved as perfect-power identities)
theorem kepler_4 : 4 ^ 3 = 8 ^ 2 := by native_decide   -- 4^(3/2) = 8
theorem kepler_9 : 9 ^ 3 = 27 ^ 2 := by native_decide  -- 9^(3/2) = 27

-- The Kepler images are framework constants
theorem kepler_4_is_rank_E8 : (8 : Nat) = rank_E8 := by native_decide
theorem kepler_9_is_nc_cubed : (27 : Nat) = n_c ^ 3 := by native_decide

-- Periods T(x) = x^(3/2) + 1
theorem period_at_4 : 8 + 1 = n_c ^ 2 := by native_decide         -- 9 = h^∨(F₄)
theorem period_at_9 : 27 + 1 = σ₁.toNat * b := by native_decide   -- 28 = dim SO(8)

-- Period ratio T(9)/T(1) = 14 = dim G₂
theorem period_ratio : 28 / 2 = 2 * b := by native_decide

-- Frequency denominators (Ω·M at each orbit)
theorem freq_retro_photon : (7 : Nat) = b := by native_decide           -- 1/b
theorem freq_pro_photon : (9 : Nat) = n_c ^ 2 := by native_decide      -- 1/n_c²
theorem freq_retro_isco : (26 : Nat) = 2 * 13 := by native_decide      -- 1/(2N₊)
theorem freq_pro_isco : (28 : Nat) = σ₁.toNat * b := by native_decide  -- 1/dim SO(8)

-- The (3,4,5) triple emerges from BPT differences
theorem bpt_diff_nc : 4 - 1 = n_c := by native_decide

end Framework.Substrate.Ch4
