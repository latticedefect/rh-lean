import RHClose.BandPencil
import RHClose.BandCertData
import RHClose.IntMatrixCheck

/-! The certificate's `M`, `R` rows 0–14 are the rounded entry windows. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandEnclRows

open RHClose.IntMatrixCheck RHClose.BandCertData RHClose.BandPencil RHClose.BandPencilCore

theorem mrow_0 : ∀ l < 45, ent M 0 l = fl (E0 (min 0 l) (max 0 l - min 0 l) * 2 ^ 100) ∧ ent R 0 l = fl (Er (min 0 l) (max 0 l - min 0 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_1 : ∀ l < 45, ent M 1 l = fl (E0 (min 1 l) (max 1 l - min 1 l) * 2 ^ 100) ∧ ent R 1 l = fl (Er (min 1 l) (max 1 l - min 1 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_2 : ∀ l < 45, ent M 2 l = fl (E0 (min 2 l) (max 2 l - min 2 l) * 2 ^ 100) ∧ ent R 2 l = fl (Er (min 2 l) (max 2 l - min 2 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_3 : ∀ l < 45, ent M 3 l = fl (E0 (min 3 l) (max 3 l - min 3 l) * 2 ^ 100) ∧ ent R 3 l = fl (Er (min 3 l) (max 3 l - min 3 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_4 : ∀ l < 45, ent M 4 l = fl (E0 (min 4 l) (max 4 l - min 4 l) * 2 ^ 100) ∧ ent R 4 l = fl (Er (min 4 l) (max 4 l - min 4 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_5 : ∀ l < 45, ent M 5 l = fl (E0 (min 5 l) (max 5 l - min 5 l) * 2 ^ 100) ∧ ent R 5 l = fl (Er (min 5 l) (max 5 l - min 5 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_6 : ∀ l < 45, ent M 6 l = fl (E0 (min 6 l) (max 6 l - min 6 l) * 2 ^ 100) ∧ ent R 6 l = fl (Er (min 6 l) (max 6 l - min 6 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_7 : ∀ l < 45, ent M 7 l = fl (E0 (min 7 l) (max 7 l - min 7 l) * 2 ^ 100) ∧ ent R 7 l = fl (Er (min 7 l) (max 7 l - min 7 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_8 : ∀ l < 45, ent M 8 l = fl (E0 (min 8 l) (max 8 l - min 8 l) * 2 ^ 100) ∧ ent R 8 l = fl (Er (min 8 l) (max 8 l - min 8 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_9 : ∀ l < 45, ent M 9 l = fl (E0 (min 9 l) (max 9 l - min 9 l) * 2 ^ 100) ∧ ent R 9 l = fl (Er (min 9 l) (max 9 l - min 9 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_10 : ∀ l < 45, ent M 10 l = fl (E0 (min 10 l) (max 10 l - min 10 l) * 2 ^ 100) ∧ ent R 10 l = fl (Er (min 10 l) (max 10 l - min 10 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_11 : ∀ l < 45, ent M 11 l = fl (E0 (min 11 l) (max 11 l - min 11 l) * 2 ^ 100) ∧ ent R 11 l = fl (Er (min 11 l) (max 11 l - min 11 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_12 : ∀ l < 45, ent M 12 l = fl (E0 (min 12 l) (max 12 l - min 12 l) * 2 ^ 100) ∧ ent R 12 l = fl (Er (min 12 l) (max 12 l - min 12 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_13 : ∀ l < 45, ent M 13 l = fl (E0 (min 13 l) (max 13 l - min 13 l) * 2 ^ 100) ∧ ent R 13 l = fl (Er (min 13 l) (max 13 l - min 13 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_14 : ∀ l < 45, ent M 14 l = fl (E0 (min 14 l) (max 14 l - min 14 l) * 2 ^ 100) ∧ ent R 14 l = fl (Er (min 14 l) (max 14 l - min 14 l) * 2 ^ 100) + 2 := by decide +kernel

end RHClose.BandEnclRows

#print axioms RHClose.BandEnclRows.mrow_14
