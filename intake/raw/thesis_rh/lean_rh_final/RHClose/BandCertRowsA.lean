import Mathlib.Tactic.IntervalCases
import RHClose.IntMatrixCheck
import RHClose.BandCertData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandCertRowsA

open RHClose.IntMatrixCheck RHClose.BandCertData

theorem arow_0 : WabsT.getD 0 [] = R.map (dot ((absRows VT).getD 0 [])) := by decide +kernel
theorem arow_1 : WabsT.getD 1 [] = R.map (dot ((absRows VT).getD 1 [])) := by decide +kernel
theorem arow_2 : WabsT.getD 2 [] = R.map (dot ((absRows VT).getD 2 [])) := by decide +kernel
theorem arow_3 : WabsT.getD 3 [] = R.map (dot ((absRows VT).getD 3 [])) := by decide +kernel
theorem arow_4 : WabsT.getD 4 [] = R.map (dot ((absRows VT).getD 4 [])) := by decide +kernel
theorem arow_5 : WabsT.getD 5 [] = R.map (dot ((absRows VT).getD 5 [])) := by decide +kernel
theorem arow_6 : WabsT.getD 6 [] = R.map (dot ((absRows VT).getD 6 [])) := by decide +kernel
theorem arow_7 : WabsT.getD 7 [] = R.map (dot ((absRows VT).getD 7 [])) := by decide +kernel
theorem arow_8 : WabsT.getD 8 [] = R.map (dot ((absRows VT).getD 8 [])) := by decide +kernel
theorem arow_9 : WabsT.getD 9 [] = R.map (dot ((absRows VT).getD 9 [])) := by decide +kernel
theorem arow_10 : WabsT.getD 10 [] = R.map (dot ((absRows VT).getD 10 [])) := by decide +kernel
theorem arow_11 : WabsT.getD 11 [] = R.map (dot ((absRows VT).getD 11 [])) := by decide +kernel
theorem arow_12 : WabsT.getD 12 [] = R.map (dot ((absRows VT).getD 12 [])) := by decide +kernel
theorem arow_13 : WabsT.getD 13 [] = R.map (dot ((absRows VT).getD 13 [])) := by decide +kernel
theorem arow_14 : WabsT.getD 14 [] = R.map (dot ((absRows VT).getD 14 [])) := by decide +kernel
theorem arow_15 : WabsT.getD 15 [] = R.map (dot ((absRows VT).getD 15 [])) := by decide +kernel
theorem arow_16 : WabsT.getD 16 [] = R.map (dot ((absRows VT).getD 16 [])) := by decide +kernel
theorem arow_17 : WabsT.getD 17 [] = R.map (dot ((absRows VT).getD 17 [])) := by decide +kernel
theorem arow_18 : WabsT.getD 18 [] = R.map (dot ((absRows VT).getD 18 [])) := by decide +kernel
theorem arow_19 : WabsT.getD 19 [] = R.map (dot ((absRows VT).getD 19 [])) := by decide +kernel
theorem arow_20 : WabsT.getD 20 [] = R.map (dot ((absRows VT).getD 20 [])) := by decide +kernel
theorem arow_21 : WabsT.getD 21 [] = R.map (dot ((absRows VT).getD 21 [])) := by decide +kernel
theorem arow_22 : WabsT.getD 22 [] = R.map (dot ((absRows VT).getD 22 [])) := by decide +kernel
theorem arow_23 : WabsT.getD 23 [] = R.map (dot ((absRows VT).getD 23 [])) := by decide +kernel
theorem arow_24 : WabsT.getD 24 [] = R.map (dot ((absRows VT).getD 24 [])) := by decide +kernel
theorem arow_25 : WabsT.getD 25 [] = R.map (dot ((absRows VT).getD 25 [])) := by decide +kernel
theorem arow_26 : WabsT.getD 26 [] = R.map (dot ((absRows VT).getD 26 [])) := by decide +kernel
theorem arow_27 : WabsT.getD 27 [] = R.map (dot ((absRows VT).getD 27 [])) := by decide +kernel
theorem arow_28 : WabsT.getD 28 [] = R.map (dot ((absRows VT).getD 28 [])) := by decide +kernel
theorem arow_29 : WabsT.getD 29 [] = R.map (dot ((absRows VT).getD 29 [])) := by decide +kernel
theorem arow_30 : WabsT.getD 30 [] = R.map (dot ((absRows VT).getD 30 [])) := by decide +kernel
theorem arow_31 : WabsT.getD 31 [] = R.map (dot ((absRows VT).getD 31 [])) := by decide +kernel
theorem arow_32 : WabsT.getD 32 [] = R.map (dot ((absRows VT).getD 32 [])) := by decide +kernel
theorem arow_33 : WabsT.getD 33 [] = R.map (dot ((absRows VT).getD 33 [])) := by decide +kernel
theorem arow_34 : WabsT.getD 34 [] = R.map (dot ((absRows VT).getD 34 [])) := by decide +kernel
theorem arow_35 : WabsT.getD 35 [] = R.map (dot ((absRows VT).getD 35 [])) := by decide +kernel
theorem arow_36 : WabsT.getD 36 [] = R.map (dot ((absRows VT).getD 36 [])) := by decide +kernel
theorem arow_37 : WabsT.getD 37 [] = R.map (dot ((absRows VT).getD 37 [])) := by decide +kernel
theorem arow_38 : WabsT.getD 38 [] = R.map (dot ((absRows VT).getD 38 [])) := by decide +kernel
theorem arow_39 : WabsT.getD 39 [] = R.map (dot ((absRows VT).getD 39 [])) := by decide +kernel
theorem arow_40 : WabsT.getD 40 [] = R.map (dot ((absRows VT).getD 40 [])) := by decide +kernel
theorem arow_41 : WabsT.getD 41 [] = R.map (dot ((absRows VT).getD 41 [])) := by decide +kernel
theorem arow_42 : WabsT.getD 42 [] = R.map (dot ((absRows VT).getD 42 [])) := by decide +kernel
theorem arow_43 : WabsT.getD 43 [] = R.map (dot ((absRows VT).getD 43 [])) := by decide +kernel
theorem arow_44 : WabsT.getD 44 [] = R.map (dot ((absRows VT).getD 44 [])) := by decide +kernel

theorem all : ∀ j : Fin 45, WabsT.getD j [] = R.map (dot ((absRows VT).getD j [])) := by
  intro ⟨i, hi⟩
  interval_cases i
  · exact arow_0
  · exact arow_1
  · exact arow_2
  · exact arow_3
  · exact arow_4
  · exact arow_5
  · exact arow_6
  · exact arow_7
  · exact arow_8
  · exact arow_9
  · exact arow_10
  · exact arow_11
  · exact arow_12
  · exact arow_13
  · exact arow_14
  · exact arow_15
  · exact arow_16
  · exact arow_17
  · exact arow_18
  · exact arow_19
  · exact arow_20
  · exact arow_21
  · exact arow_22
  · exact arow_23
  · exact arow_24
  · exact arow_25
  · exact arow_26
  · exact arow_27
  · exact arow_28
  · exact arow_29
  · exact arow_30
  · exact arow_31
  · exact arow_32
  · exact arow_33
  · exact arow_34
  · exact arow_35
  · exact arow_36
  · exact arow_37
  · exact arow_38
  · exact arow_39
  · exact arow_40
  · exact arow_41
  · exact arow_42
  · exact arow_43
  · exact arow_44

end RHClose.BandCertRowsA

#print axioms RHClose.BandCertRowsA.all
