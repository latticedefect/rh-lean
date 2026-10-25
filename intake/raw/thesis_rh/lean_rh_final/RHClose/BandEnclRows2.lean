import RHClose.BandPencil
import RHClose.BandCertData
import RHClose.IntMatrixCheck

/-! The certificate's `M`, `R` rows 30–44 are the rounded entry windows. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandEnclRows

open RHClose.IntMatrixCheck RHClose.BandCertData RHClose.BandPencil RHClose.BandPencilCore

theorem mrow_30 : ∀ l < 45, ent M 30 l = fl (E0 (min 30 l) (max 30 l - min 30 l) * 2 ^ 100) ∧ ent R 30 l = fl (Er (min 30 l) (max 30 l - min 30 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_31 : ∀ l < 45, ent M 31 l = fl (E0 (min 31 l) (max 31 l - min 31 l) * 2 ^ 100) ∧ ent R 31 l = fl (Er (min 31 l) (max 31 l - min 31 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_32 : ∀ l < 45, ent M 32 l = fl (E0 (min 32 l) (max 32 l - min 32 l) * 2 ^ 100) ∧ ent R 32 l = fl (Er (min 32 l) (max 32 l - min 32 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_33 : ∀ l < 45, ent M 33 l = fl (E0 (min 33 l) (max 33 l - min 33 l) * 2 ^ 100) ∧ ent R 33 l = fl (Er (min 33 l) (max 33 l - min 33 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_34 : ∀ l < 45, ent M 34 l = fl (E0 (min 34 l) (max 34 l - min 34 l) * 2 ^ 100) ∧ ent R 34 l = fl (Er (min 34 l) (max 34 l - min 34 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_35 : ∀ l < 45, ent M 35 l = fl (E0 (min 35 l) (max 35 l - min 35 l) * 2 ^ 100) ∧ ent R 35 l = fl (Er (min 35 l) (max 35 l - min 35 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_36 : ∀ l < 45, ent M 36 l = fl (E0 (min 36 l) (max 36 l - min 36 l) * 2 ^ 100) ∧ ent R 36 l = fl (Er (min 36 l) (max 36 l - min 36 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_37 : ∀ l < 45, ent M 37 l = fl (E0 (min 37 l) (max 37 l - min 37 l) * 2 ^ 100) ∧ ent R 37 l = fl (Er (min 37 l) (max 37 l - min 37 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_38 : ∀ l < 45, ent M 38 l = fl (E0 (min 38 l) (max 38 l - min 38 l) * 2 ^ 100) ∧ ent R 38 l = fl (Er (min 38 l) (max 38 l - min 38 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_39 : ∀ l < 45, ent M 39 l = fl (E0 (min 39 l) (max 39 l - min 39 l) * 2 ^ 100) ∧ ent R 39 l = fl (Er (min 39 l) (max 39 l - min 39 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_40 : ∀ l < 45, ent M 40 l = fl (E0 (min 40 l) (max 40 l - min 40 l) * 2 ^ 100) ∧ ent R 40 l = fl (Er (min 40 l) (max 40 l - min 40 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_41 : ∀ l < 45, ent M 41 l = fl (E0 (min 41 l) (max 41 l - min 41 l) * 2 ^ 100) ∧ ent R 41 l = fl (Er (min 41 l) (max 41 l - min 41 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_42 : ∀ l < 45, ent M 42 l = fl (E0 (min 42 l) (max 42 l - min 42 l) * 2 ^ 100) ∧ ent R 42 l = fl (Er (min 42 l) (max 42 l - min 42 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_43 : ∀ l < 45, ent M 43 l = fl (E0 (min 43 l) (max 43 l - min 43 l) * 2 ^ 100) ∧ ent R 43 l = fl (Er (min 43 l) (max 43 l - min 43 l) * 2 ^ 100) + 2 := by decide +kernel
theorem mrow_44 : ∀ l < 45, ent M 44 l = fl (E0 (min 44 l) (max 44 l - min 44 l) * 2 ^ 100) ∧ ent R 44 l = fl (Er (min 44 l) (max 44 l - min 44 l) * 2 ^ 100) + 2 := by decide +kernel

end RHClose.BandEnclRows

#print axioms RHClose.BandEnclRows.mrow_44
