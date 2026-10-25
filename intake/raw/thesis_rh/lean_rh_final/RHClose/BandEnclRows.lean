import RHClose.BandEnclRows0
import RHClose.BandEnclRows1
import RHClose.BandEnclRows2

/-! The certificate's `M`, `R` are the rounded entry windows: dispatch over the 45 rows. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandEnclRows

open RHClose.IntMatrixCheck RHClose.BandCertData RHClose.BandPencil RHClose.BandPencilCore

theorem mrow (k : ℕ) (hk : k < 45) : ∀ l < 45, ent M k l = fl (E0 (min k l) (max k l - min k l) * 2 ^ 100) ∧
    ent R k l = fl (Er (min k l) (max k l - min k l) * 2 ^ 100) + 2 := by
  interval_cases k
  · exact mrow_0
  · exact mrow_1
  · exact mrow_2
  · exact mrow_3
  · exact mrow_4
  · exact mrow_5
  · exact mrow_6
  · exact mrow_7
  · exact mrow_8
  · exact mrow_9
  · exact mrow_10
  · exact mrow_11
  · exact mrow_12
  · exact mrow_13
  · exact mrow_14
  · exact mrow_15
  · exact mrow_16
  · exact mrow_17
  · exact mrow_18
  · exact mrow_19
  · exact mrow_20
  · exact mrow_21
  · exact mrow_22
  · exact mrow_23
  · exact mrow_24
  · exact mrow_25
  · exact mrow_26
  · exact mrow_27
  · exact mrow_28
  · exact mrow_29
  · exact mrow_30
  · exact mrow_31
  · exact mrow_32
  · exact mrow_33
  · exact mrow_34
  · exact mrow_35
  · exact mrow_36
  · exact mrow_37
  · exact mrow_38
  · exact mrow_39
  · exact mrow_40
  · exact mrow_41
  · exact mrow_42
  · exact mrow_43
  · exact mrow_44

end RHClose.BandEnclRows

#print axioms RHClose.BandEnclRows.mrow
