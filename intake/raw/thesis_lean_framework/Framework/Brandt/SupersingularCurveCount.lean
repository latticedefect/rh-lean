import Framework.Bedrock.Constants
import LeanSage

/-!
# `SupersingularCurveCount` — 15 supersingular curves at level 167

## i. Overview

The supersingular curve count H(167) = 15 = 1 + 2 + 12 (photon + golden +
matter), matching the charpoly factorization (T−3)(T²+T−1)Q_b(T) of B₂(167)
(Ch 5 §5.2). Computed via the Eichler-Deuring formula: ⌊167/12⌋ + 2 = 15.

## ii. Key results

- `charpoly_factor_dim_sum`: 15 = 1 + 2 + 12
- `eichler_deuring_at_167`: 15 = ⌊167/12⌋ + 2

## iii. References

- Chapter 5 §5.2, Chapter 4 §4.1.7
- `Framework/Bedrock/Constants.lean` — H_167, Z_A
-/

namespace Framework.Brandt.SupersingularCount

open Framework.Constants

/-- **15 = 1 + 2 + 12** (photon + golden + matter charpoly factors). -/
theorem charpoly_factor_dim_sum : H_167 = 1 + 2 + 12 := by sage

/-- **Eichler-Deuring at 167**: ⌊167/12⌋ + 2 = 13 + 2 = 15.
    The +2 from 167 ≡ 11 mod 12 (both j=0 and j=1728 supersingular). -/
theorem eichler_deuring_at_167 : H_167 = 167 / Z_A + 2 := by sage  -- floor division (Nat), not real division

/-- H(167) = dim SU(4) adjoint = 15. -/
theorem supersingular_eq_SU4_adjoint : H_167 = 15 := by sage

/-- 15 = 3 · 5 = n_c · S. -/
theorem fifteen_eq_nc_times_S : H_167 = n_c * S := by sage

end Framework.Brandt.SupersingularCount
