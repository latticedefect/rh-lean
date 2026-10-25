import Mathlib.Tactic.IntervalCases
import RHClose.IntMatrixCheck
import RHClose.BandCertData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandCertRowsD

open RHClose.IntMatrixCheck RHClose.BandCertData

theorem drow_0 : domRow C E 0 := by decide +kernel
theorem drow_1 : domRow C E 1 := by decide +kernel
theorem drow_2 : domRow C E 2 := by decide +kernel
theorem drow_3 : domRow C E 3 := by decide +kernel
theorem drow_4 : domRow C E 4 := by decide +kernel
theorem drow_5 : domRow C E 5 := by decide +kernel
theorem drow_6 : domRow C E 6 := by decide +kernel
theorem drow_7 : domRow C E 7 := by decide +kernel
theorem drow_8 : domRow C E 8 := by decide +kernel
theorem drow_9 : domRow C E 9 := by decide +kernel
theorem drow_10 : domRow C E 10 := by decide +kernel
theorem drow_11 : domRow C E 11 := by decide +kernel
theorem drow_12 : domRow C E 12 := by decide +kernel
theorem drow_13 : domRow C E 13 := by decide +kernel
theorem drow_14 : domRow C E 14 := by decide +kernel
theorem drow_15 : domRow C E 15 := by decide +kernel
theorem drow_16 : domRow C E 16 := by decide +kernel
theorem drow_17 : domRow C E 17 := by decide +kernel
theorem drow_18 : domRow C E 18 := by decide +kernel
theorem drow_19 : domRow C E 19 := by decide +kernel
theorem drow_20 : domRow C E 20 := by decide +kernel
theorem drow_21 : domRow C E 21 := by decide +kernel
theorem drow_22 : domRow C E 22 := by decide +kernel
theorem drow_23 : domRow C E 23 := by decide +kernel
theorem drow_24 : domRow C E 24 := by decide +kernel
theorem drow_25 : domRow C E 25 := by decide +kernel
theorem drow_26 : domRow C E 26 := by decide +kernel
theorem drow_27 : domRow C E 27 := by decide +kernel
theorem drow_28 : domRow C E 28 := by decide +kernel
theorem drow_29 : domRow C E 29 := by decide +kernel
theorem drow_30 : domRow C E 30 := by decide +kernel
theorem drow_31 : domRow C E 31 := by decide +kernel
theorem drow_32 : domRow C E 32 := by decide +kernel
theorem drow_33 : domRow C E 33 := by decide +kernel
theorem drow_34 : domRow C E 34 := by decide +kernel
theorem drow_35 : domRow C E 35 := by decide +kernel
theorem drow_36 : domRow C E 36 := by decide +kernel
theorem drow_37 : domRow C E 37 := by decide +kernel
theorem drow_38 : domRow C E 38 := by decide +kernel
theorem drow_39 : domRow C E 39 := by decide +kernel
theorem drow_40 : domRow C E 40 := by decide +kernel
theorem drow_41 : domRow C E 41 := by decide +kernel
theorem drow_42 : domRow C E 42 := by decide +kernel
theorem drow_43 : domRow C E 43 := by decide +kernel
theorem drow_44 : domRow C E 44 := by decide +kernel

theorem all : ∀ i : Fin 45, domRow C E i := by
  intro ⟨i, hi⟩
  interval_cases i
  · exact drow_0
  · exact drow_1
  · exact drow_2
  · exact drow_3
  · exact drow_4
  · exact drow_5
  · exact drow_6
  · exact drow_7
  · exact drow_8
  · exact drow_9
  · exact drow_10
  · exact drow_11
  · exact drow_12
  · exact drow_13
  · exact drow_14
  · exact drow_15
  · exact drow_16
  · exact drow_17
  · exact drow_18
  · exact drow_19
  · exact drow_20
  · exact drow_21
  · exact drow_22
  · exact drow_23
  · exact drow_24
  · exact drow_25
  · exact drow_26
  · exact drow_27
  · exact drow_28
  · exact drow_29
  · exact drow_30
  · exact drow_31
  · exact drow_32
  · exact drow_33
  · exact drow_34
  · exact drow_35
  · exact drow_36
  · exact drow_37
  · exact drow_38
  · exact drow_39
  · exact drow_40
  · exact drow_41
  · exact drow_42
  · exact drow_43
  · exact drow_44

end RHClose.BandCertRowsD

#print axioms RHClose.BandCertRowsD.all
