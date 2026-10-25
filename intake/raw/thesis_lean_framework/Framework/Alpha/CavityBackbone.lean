import Framework.Bedrock.Constants
import LeanSage

/-!
# `CavityBackbone` — α's leading integer 137 = NB₆ − b = 144 − 7

## i. Overview

α⁻¹'s leading integer is the cavity backbone: 137 = NB₆ − b = 144 − 7.
NB₆ = 144 is the closed non-backtracking 6-walk count on B₂(167), proved
from the real matrix in `BrandtMatrix167.nb6_is_144`. b = 7 is the Fano
frustration count. The full 15-digit α⁻¹ = 137.035999084 is:

  α⁻¹ = 137 + Tr[B(βI − B)⁻¹] + δ

where the resolvent ≈ 0.032 and δ is the det-A-forced vacuum digits.

## ii. Key results

- `cavity_backbone`: NB₆ − b = 137 (from Constants, Sage-verified)
- Connection to BrandtMatrix167 via Constants.NB₆

## iii. References

- Chapter 6 §6.2
- `Framework/Bedrock/Constants.lean` — NB₆, b, cavity_backbone
- `Framework/Brandt/BrandtMatrix167.lean` — nb6_is_144
- `Framework/Alpha/ResolventContraction.lean` — Banach FPT for the iteration
-/

namespace Framework.Alpha.Cavity

open Framework.Constants

/-- **The cavity backbone**: NB₆ − b = 144 − 7 = 137 (Sage-verified).
    Leading integer of α⁻¹. The 8D EM cavity minus the 16D Fano frustration. -/
theorem cavity_backbone : NB₆ - (b : ℤ) = 137 := by sage

/-- NB₆ = Z_A² = 144 (five independent readings of the same integer). -/
theorem nb6_eq_Z_A_sq : NB₆ = (Z_A : ℤ) ^ 2 := by sage

/-- The Higgs uses the SAME cavity with a different shift:
    NB₆ − β₀ = 144 − 11 = 133 (the Higgs backbone). -/
theorem higgs_from_same_cavity : NB₆ - (β₀ : ℤ) = 133 := by sage

/-- The two cavity shifts differ by β₀ − b = 11 − 7 = 4 = σ₁. -/
theorem cavity_shift_difference : (β₀ : ℤ) - (b : ℤ) = σ₁ := by sage

end Framework.Alpha.Cavity
