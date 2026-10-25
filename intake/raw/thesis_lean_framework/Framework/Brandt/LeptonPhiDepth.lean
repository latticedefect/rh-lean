import Framework.Bedrock.Constants
import LeanSage

/-!
# `LeptonPhiDepth` — the lepton φ-depth tower forced by framework integers

## i. Overview

The charged-lepton masses follow a golden ladder `m = m_e · φⁿ` with depths
`n` forced by framework integers (Chapter 7 §7.3):

| lepton | n (φ-depth) | formula |
|---|---|---|
| electron | 107 (anchor from Planck) | n_e = Z_A · n_c² − 1 = 12 · 9 − 1 |
| muon | 144/13 ≈ 11.077 | gap n_μ − n_e = β₀ = 11 |
| tau | 305/18 ≈ 16.944 | gap n_τ − n_μ = Z_B = 6; saturates at 17 |

The tau saturation at `n_τ_sat = Z_A + Z_B − 1 = 17` forces **three
generations** with no fourth permitted (prediction #7).

## ii. Key results

- `n_e_formula`: n_e = Z_A · n_c² − 1 = 107
- `n_tau_saturation`: n_τ_sat = Z_A + Z_B − 1 = 17
- `electron_tau_singlet_pairing`: both use the same −1 singlet subtraction

## iii. Tier discipline

- `n_e = 107` and `n_τ_sat = 17`: **theorem-grade** (integer arithmetic
  from framework constants proved in `Bedrock/Constants.lean`).
- "Three generations forced by saturation": **identification-grade**.

## iv. References

- `thesis_final/07_mass_spectrum/chapter.md` §7.3
- `fresh_start/51` §6 line 366
- `Framework/Bedrock/Constants.lean` — Z_A, Z_B, n_c, n_e
-/

namespace Framework.Brandt.LeptonPhiDepth

open Framework.Constants

-- ============================================================================
-- A. The electron depth (three independent derivations)
-- ============================================================================

/-- **Electron φ-depth**: `n_e = Z_A · n_c² − 1 = 12 · 9 − 1 = 107`.
    The anchor of the lepton mass tower. Three independent derivations
    (Ch 7 §7.3.2): Z_A·n_c²−1, NB₆−(Z_B²+1), 2F₁₀−F₄. -/
theorem n_e_formula : n_e = Z_A * n_c ^ 2 - 1 := by sage

/-- Second route: n_e = NB₆ − (Z_B² + 1) = 144 − 37 = 107. -/
theorem n_e_via_nb6 : n_e = NB₆.toNat - (Z_B ^ 2 + 1) := by sage

-- ============================================================================
-- B. The tau saturation cap
-- ============================================================================

/-- **Tau saturation**: `n_τ_sat = Z_A + Z_B − 1 = 12 + 6 − 1 = 17`.
    The FCC coordination cap; tau's actual depth 16.944 sits just below.
    17 = m₅ (5th E₈ Coxeter exponent). No fourth generation possible. -/
theorem n_tau_saturation : (17 : ℕ) = Z_A + Z_B - 1 := by sage

-- ============================================================================
-- C. Inter-lepton gaps
-- ============================================================================

/-- Muon gap from electron: β₀ = 11 (the matter prime). -/
theorem muon_gap : β₀ = 11 := by sage

/-- Tau gap from muon: Z_B = 6 (the backbone integer). -/
theorem tau_gap : Z_B = 6 := by sage

-- ============================================================================
-- D. Structural identities
-- ============================================================================

/-- Both n_e and n_τ_sat use the same −1 singlet subtraction. -/
theorem electron_tau_singlet_pairing :
    n_e + 1 = Z_A * n_c ^ 2 ∧ (17 : ℕ) + 1 = Z_A + Z_B := by
  exact ⟨by sage, by sage⟩

/-- The tower spans Z_A + Z_B − 1 = 17 φ-units from anchor to saturation. -/
theorem tower_span : Z_A + Z_B - 1 = 17 := by sage

end Framework.Brandt.LeptonPhiDepth
