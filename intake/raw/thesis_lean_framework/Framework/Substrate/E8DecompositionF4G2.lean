import Framework.Bedrock.Constants
import LeanSage

/-!
# `E8DecompositionF4G2` — E₈ = F₄ × G₂: 248 = (52,1) + (1,14) + (26,7)

## i. Overview

The E₈ adjoint representation branches under the maximal subgroup F₄ × G₂ as
248 = (52,1) ⊕ (1,14) ⊕ (26,7). F₄ is the matter side, G₂ is the gauge side
(Ch 8 §8.2). All dimensions from `Bedrock/Constants.lean`.

## ii. Key results

- `e8_branching_dim`: 248 = 52 + 14 + 26·7 (Sage-verified)
- `bifundamental_dim`: 26 · 7 = 182

## iii. References

- Chapter 8 §8.2, Slansky 1981
- `Framework/Bedrock/Constants.lean` — dim_F4, dim_G2, roots_E8
-/

namespace Framework.Substrate.E8F4G2

open Framework.Constants

/-- dim F₄ fundamental = 26 (target of orbit-b → F₄(26) matter bridge). -/
abbrev dimF4Fund : ℕ := 26

/-- dim G₂ fundamental = 7 = b (the imaginary octonions). -/
abbrev dimG2Fund : ℕ := 7

/-- **E₈ = F₄ × G₂ branching**: 248 = 52 + 14 + 26·7 (Sage-verified). -/
theorem e8_branching_dim :
    (248 : ℕ) = dim_F4 + dim_G2 + dimF4Fund * dimG2Fund := by sage

/-- The bifundamental (26,7) has dimension 26 · 7 = 182. -/
theorem bifundamental_dim : dimF4Fund * dimG2Fund = 182 := by sage

/-- G₂ fundamental = b (Fano line count). -/
theorem g2_fund_eq_b : dimG2Fund = b := by sage

/-- The singlet pieces: 52 + 14 = 66 = 248 − 182. -/
theorem singlets_sum : dim_F4 + dim_G2 = 248 - dimF4Fund * dimG2Fund := by sage

end Framework.Substrate.E8F4G2
