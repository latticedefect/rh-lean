import RHClose.BandPencil
import RHClose.BandCertData
import RHClose.IntMatrixCheck

/-! The certificate's `M`, `R` rows 15–29 are the rounded entry windows. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandEnclRows

open RHClose.IntMatrixCheck RHClose.BandCertData RHClose.BandPencil RHClose.BandPencilCore

theorem mrow_15 : ∀ l < 45, ent M 15 l = fl (E0 (min 15 l) (max 15 l - min 15 l) * 2 ^ 100) ∧ ent R 15 l = fl (Er (min 15 l) (max 15 l - min 15 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_16 : ∀ l < 45, ent M 16 l = fl (E0 (min 16 l) (max 16 l - min 16 l) * 2 ^ 100) ∧ ent R 16 l = fl (Er (min 16 l) (max 16 l - min 16 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_17 : ∀ l < 45, ent M 17 l = fl (E0 (min 17 l) (max 17 l - min 17 l) * 2 ^ 100) ∧ ent R 17 l = fl (Er (min 17 l) (max 17 l - min 17 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_18 : ∀ l < 45, ent M 18 l = fl (E0 (min 18 l) (max 18 l - min 18 l) * 2 ^ 100) ∧ ent R 18 l = fl (Er (min 18 l) (max 18 l - min 18 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_19 : ∀ l < 45, ent M 19 l = fl (E0 (min 19 l) (max 19 l - min 19 l) * 2 ^ 100) ∧ ent R 19 l = fl (Er (min 19 l) (max 19 l - min 19 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_20 : ∀ l < 45, ent M 20 l = fl (E0 (min 20 l) (max 20 l - min 20 l) * 2 ^ 100) ∧ ent R 20 l = fl (Er (min 20 l) (max 20 l - min 20 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_21 : ∀ l < 45, ent M 21 l = fl (E0 (min 21 l) (max 21 l - min 21 l) * 2 ^ 100) ∧ ent R 21 l = fl (Er (min 21 l) (max 21 l - min 21 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_22 : ∀ l < 45, ent M 22 l = fl (E0 (min 22 l) (max 22 l - min 22 l) * 2 ^ 100) ∧ ent R 22 l = fl (Er (min 22 l) (max 22 l - min 22 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_23 : ∀ l < 45, ent M 23 l = fl (E0 (min 23 l) (max 23 l - min 23 l) * 2 ^ 100) ∧ ent R 23 l = fl (Er (min 23 l) (max 23 l - min 23 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_24 : ∀ l < 45, ent M 24 l = fl (E0 (min 24 l) (max 24 l - min 24 l) * 2 ^ 100) ∧ ent R 24 l = fl (Er (min 24 l) (max 24 l - min 24 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_25 : ∀ l < 45, ent M 25 l = fl (E0 (min 25 l) (max 25 l - min 25 l) * 2 ^ 100) ∧ ent R 25 l = fl (Er (min 25 l) (max 25 l - min 25 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_26 : ∀ l < 45, ent M 26 l = fl (E0 (min 26 l) (max 26 l - min 26 l) * 2 ^ 100) ∧ ent R 26 l = fl (Er (min 26 l) (max 26 l - min 26 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_27 : ∀ l < 45, ent M 27 l = fl (E0 (min 27 l) (max 27 l - min 27 l) * 2 ^ 100) ∧ ent R 27 l = fl (Er (min 27 l) (max 27 l - min 27 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_28 : ∀ l < 45, ent M 28 l = fl (E0 (min 28 l) (max 28 l - min 28 l) * 2 ^ 100) ∧ ent R 28 l = fl (Er (min 28 l) (max 28 l - min 28 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_29 : ∀ l < 45, ent M 29 l = fl (E0 (min 29 l) (max 29 l - min 29 l) * 2 ^ 100) ∧ ent R 29 l = fl (Er (min 29 l) (max 29 l - min 29 l) * 2 ^ 100) + 2 := by decide +kernel

end RHClose.BandEnclRows

#print axioms RHClose.BandEnclRows.mrow_29
