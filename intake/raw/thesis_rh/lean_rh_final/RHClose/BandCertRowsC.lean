import Mathlib.Tactic.IntervalCases
import RHClose.IntMatrixCheck
import RHClose.BandCertData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandCertRowsC

open RHClose.IntMatrixCheck RHClose.BandCertData

theorem crow_0 : C.getD 0 [] = WT.map (dot (VT.getD 0 [])) := by decide +kernel
theorem crow_1 : C.getD 1 [] = WT.map (dot (VT.getD 1 [])) := by decide +kernel
theorem crow_2 : C.getD 2 [] = WT.map (dot (VT.getD 2 [])) := by decide +kernel
theorem crow_3 : C.getD 3 [] = WT.map (dot (VT.getD 3 [])) := by decide +kernel
theorem crow_4 : C.getD 4 [] = WT.map (dot (VT.getD 4 [])) := by decide +kernel
theorem crow_5 : C.getD 5 [] = WT.map (dot (VT.getD 5 [])) := by decide +kernel
theorem crow_6 : C.getD 6 [] = WT.map (dot (VT.getD 6 [])) := by decide +kernel
theorem crow_7 : C.getD 7 [] = WT.map (dot (VT.getD 7 [])) := by decide +kernel
theorem crow_8 : C.getD 8 [] = WT.map (dot (VT.getD 8 [])) := by decide +kernel
theorem crow_9 : C.getD 9 [] = WT.map (dot (VT.getD 9 [])) := by decide +kernel
theorem crow_10 : C.getD 10 [] = WT.map (dot (VT.getD 10 [])) := by decide +kernel
theorem crow_11 : C.getD 11 [] = WT.map (dot (VT.getD 11 [])) := by decide +kernel
theorem crow_12 : C.getD 12 [] = WT.map (dot (VT.getD 12 [])) := by decide +kernel
theorem crow_13 : C.getD 13 [] = WT.map (dot (VT.getD 13 [])) := by decide +kernel
theorem crow_14 : C.getD 14 [] = WT.map (dot (VT.getD 14 [])) := by decide +kernel
theorem crow_15 : C.getD 15 [] = WT.map (dot (VT.getD 15 [])) := by decide +kernel
theorem crow_16 : C.getD 16 [] = WT.map (dot (VT.getD 16 [])) := by decide +kernel
theorem crow_17 : C.getD 17 [] = WT.map (dot (VT.getD 17 [])) := by decide +kernel
theorem crow_18 : C.getD 18 [] = WT.map (dot (VT.getD 18 [])) := by decide +kernel
theorem crow_19 : C.getD 19 [] = WT.map (dot (VT.getD 19 [])) := by decide +kernel
theorem crow_20 : C.getD 20 [] = WT.map (dot (VT.getD 20 [])) := by decide +kernel
theorem crow_21 : C.getD 21 [] = WT.map (dot (VT.getD 21 [])) := by decide +kernel
theorem crow_22 : C.getD 22 [] = WT.map (dot (VT.getD 22 [])) := by decide +kernel
theorem crow_23 : C.getD 23 [] = WT.map (dot (VT.getD 23 [])) := by decide +kernel
theorem crow_24 : C.getD 24 [] = WT.map (dot (VT.getD 24 [])) := by decide +kernel
theorem crow_25 : C.getD 25 [] = WT.map (dot (VT.getD 25 [])) := by decide +kernel
theorem crow_26 : C.getD 26 [] = WT.map (dot (VT.getD 26 [])) := by decide +kernel
theorem crow_27 : C.getD 27 [] = WT.map (dot (VT.getD 27 [])) := by decide +kernel
theorem crow_28 : C.getD 28 [] = WT.map (dot (VT.getD 28 [])) := by decide +kernel
theorem crow_29 : C.getD 29 [] = WT.map (dot (VT.getD 29 [])) := by decide +kernel
theorem crow_30 : C.getD 30 [] = WT.map (dot (VT.getD 30 [])) := by decide +kernel
theorem crow_31 : C.getD 31 [] = WT.map (dot (VT.getD 31 [])) := by decide +kernel
theorem crow_32 : C.getD 32 [] = WT.map (dot (VT.getD 32 [])) := by decide +kernel
theorem crow_33 : C.getD 33 [] = WT.map (dot (VT.getD 33 [])) := by decide +kernel
theorem crow_34 : C.getD 34 [] = WT.map (dot (VT.getD 34 [])) := by decide +kernel
theorem crow_35 : C.getD 35 [] = WT.map (dot (VT.getD 35 [])) := by decide +kernel
theorem crow_36 : C.getD 36 [] = WT.map (dot (VT.getD 36 [])) := by decide +kernel
theorem crow_37 : C.getD 37 [] = WT.map (dot (VT.getD 37 [])) := by decide +kernel
theorem crow_38 : C.getD 38 [] = WT.map (dot (VT.getD 38 [])) := by decide +kernel
theorem crow_39 : C.getD 39 [] = WT.map (dot (VT.getD 39 [])) := by decide +kernel
theorem crow_40 : C.getD 40 [] = WT.map (dot (VT.getD 40 [])) := by decide +kernel
theorem crow_41 : C.getD 41 [] = WT.map (dot (VT.getD 41 [])) := by decide +kernel
theorem crow_42 : C.getD 42 [] = WT.map (dot (VT.getD 42 [])) := by decide +kernel
theorem crow_43 : C.getD 43 [] = WT.map (dot (VT.getD 43 [])) := by decide +kernel
theorem crow_44 : C.getD 44 [] = WT.map (dot (VT.getD 44 [])) := by decide +kernel

theorem all : ∀ i : Fin 45, C.getD i [] = WT.map (dot (VT.getD i [])) := by
  intro ⟨i, hi⟩
  interval_cases i
  · exact crow_0
  · exact crow_1
  · exact crow_2
  · exact crow_3
  · exact crow_4
  · exact crow_5
  · exact crow_6
  · exact crow_7
  · exact crow_8
  · exact crow_9
  · exact crow_10
  · exact crow_11
  · exact crow_12
  · exact crow_13
  · exact crow_14
  · exact crow_15
  · exact crow_16
  · exact crow_17
  · exact crow_18
  · exact crow_19
  · exact crow_20
  · exact crow_21
  · exact crow_22
  · exact crow_23
  · exact crow_24
  · exact crow_25
  · exact crow_26
  · exact crow_27
  · exact crow_28
  · exact crow_29
  · exact crow_30
  · exact crow_31
  · exact crow_32
  · exact crow_33
  · exact crow_34
  · exact crow_35
  · exact crow_36
  · exact crow_37
  · exact crow_38
  · exact crow_39
  · exact crow_40
  · exact crow_41
  · exact crow_42
  · exact crow_43
  · exact crow_44

end RHClose.BandCertRowsC

#print axioms RHClose.BandCertRowsC.all
