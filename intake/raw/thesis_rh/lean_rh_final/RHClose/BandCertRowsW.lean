import Mathlib.Tactic.IntervalCases
import RHClose.IntMatrixCheck
import RHClose.BandCertData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandCertRowsW

open RHClose.IntMatrixCheck RHClose.BandCertData

theorem wrow_0 : WT.getD 0 [] = M.map (dot (VT.getD 0 [])) := by decide +kernel
theorem wrow_1 : WT.getD 1 [] = M.map (dot (VT.getD 1 [])) := by decide +kernel
theorem wrow_2 : WT.getD 2 [] = M.map (dot (VT.getD 2 [])) := by decide +kernel
theorem wrow_3 : WT.getD 3 [] = M.map (dot (VT.getD 3 [])) := by decide +kernel
theorem wrow_4 : WT.getD 4 [] = M.map (dot (VT.getD 4 [])) := by decide +kernel
theorem wrow_5 : WT.getD 5 [] = M.map (dot (VT.getD 5 [])) := by decide +kernel
theorem wrow_6 : WT.getD 6 [] = M.map (dot (VT.getD 6 [])) := by decide +kernel
theorem wrow_7 : WT.getD 7 [] = M.map (dot (VT.getD 7 [])) := by decide +kernel
theorem wrow_8 : WT.getD 8 [] = M.map (dot (VT.getD 8 [])) := by decide +kernel
theorem wrow_9 : WT.getD 9 [] = M.map (dot (VT.getD 9 [])) := by decide +kernel
theorem wrow_10 : WT.getD 10 [] = M.map (dot (VT.getD 10 [])) := by decide +kernel
theorem wrow_11 : WT.getD 11 [] = M.map (dot (VT.getD 11 [])) := by decide +kernel
theorem wrow_12 : WT.getD 12 [] = M.map (dot (VT.getD 12 [])) := by decide +kernel
theorem wrow_13 : WT.getD 13 [] = M.map (dot (VT.getD 13 [])) := by decide +kernel
theorem wrow_14 : WT.getD 14 [] = M.map (dot (VT.getD 14 [])) := by decide +kernel
theorem wrow_15 : WT.getD 15 [] = M.map (dot (VT.getD 15 [])) := by decide +kernel
theorem wrow_16 : WT.getD 16 [] = M.map (dot (VT.getD 16 [])) := by decide +kernel
theorem wrow_17 : WT.getD 17 [] = M.map (dot (VT.getD 17 [])) := by decide +kernel
theorem wrow_18 : WT.getD 18 [] = M.map (dot (VT.getD 18 [])) := by decide +kernel
theorem wrow_19 : WT.getD 19 [] = M.map (dot (VT.getD 19 [])) := by decide +kernel
theorem wrow_20 : WT.getD 20 [] = M.map (dot (VT.getD 20 [])) := by decide +kernel
theorem wrow_21 : WT.getD 21 [] = M.map (dot (VT.getD 21 [])) := by decide +kernel
theorem wrow_22 : WT.getD 22 [] = M.map (dot (VT.getD 22 [])) := by decide +kernel
theorem wrow_23 : WT.getD 23 [] = M.map (dot (VT.getD 23 [])) := by decide +kernel
theorem wrow_24 : WT.getD 24 [] = M.map (dot (VT.getD 24 [])) := by decide +kernel
theorem wrow_25 : WT.getD 25 [] = M.map (dot (VT.getD 25 [])) := by decide +kernel
theorem wrow_26 : WT.getD 26 [] = M.map (dot (VT.getD 26 [])) := by decide +kernel
theorem wrow_27 : WT.getD 27 [] = M.map (dot (VT.getD 27 [])) := by decide +kernel
theorem wrow_28 : WT.getD 28 [] = M.map (dot (VT.getD 28 [])) := by decide +kernel
theorem wrow_29 : WT.getD 29 [] = M.map (dot (VT.getD 29 [])) := by decide +kernel
theorem wrow_30 : WT.getD 30 [] = M.map (dot (VT.getD 30 [])) := by decide +kernel
theorem wrow_31 : WT.getD 31 [] = M.map (dot (VT.getD 31 [])) := by decide +kernel
theorem wrow_32 : WT.getD 32 [] = M.map (dot (VT.getD 32 [])) := by decide +kernel
theorem wrow_33 : WT.getD 33 [] = M.map (dot (VT.getD 33 [])) := by decide +kernel
theorem wrow_34 : WT.getD 34 [] = M.map (dot (VT.getD 34 [])) := by decide +kernel
theorem wrow_35 : WT.getD 35 [] = M.map (dot (VT.getD 35 [])) := by decide +kernel
theorem wrow_36 : WT.getD 36 [] = M.map (dot (VT.getD 36 [])) := by decide +kernel
theorem wrow_37 : WT.getD 37 [] = M.map (dot (VT.getD 37 [])) := by decide +kernel
theorem wrow_38 : WT.getD 38 [] = M.map (dot (VT.getD 38 [])) := by decide +kernel
theorem wrow_39 : WT.getD 39 [] = M.map (dot (VT.getD 39 [])) := by decide +kernel
theorem wrow_40 : WT.getD 40 [] = M.map (dot (VT.getD 40 [])) := by decide +kernel
theorem wrow_41 : WT.getD 41 [] = M.map (dot (VT.getD 41 [])) := by decide +kernel
theorem wrow_42 : WT.getD 42 [] = M.map (dot (VT.getD 42 [])) := by decide +kernel
theorem wrow_43 : WT.getD 43 [] = M.map (dot (VT.getD 43 [])) := by decide +kernel
theorem wrow_44 : WT.getD 44 [] = M.map (dot (VT.getD 44 [])) := by decide +kernel

theorem all : ∀ j : Fin 45, WT.getD j [] = M.map (dot (VT.getD j [])) := by
  intro ⟨i, hi⟩
  interval_cases i
  · exact wrow_0
  · exact wrow_1
  · exact wrow_2
  · exact wrow_3
  · exact wrow_4
  · exact wrow_5
  · exact wrow_6
  · exact wrow_7
  · exact wrow_8
  · exact wrow_9
  · exact wrow_10
  · exact wrow_11
  · exact wrow_12
  · exact wrow_13
  · exact wrow_14
  · exact wrow_15
  · exact wrow_16
  · exact wrow_17
  · exact wrow_18
  · exact wrow_19
  · exact wrow_20
  · exact wrow_21
  · exact wrow_22
  · exact wrow_23
  · exact wrow_24
  · exact wrow_25
  · exact wrow_26
  · exact wrow_27
  · exact wrow_28
  · exact wrow_29
  · exact wrow_30
  · exact wrow_31
  · exact wrow_32
  · exact wrow_33
  · exact wrow_34
  · exact wrow_35
  · exact wrow_36
  · exact wrow_37
  · exact wrow_38
  · exact wrow_39
  · exact wrow_40
  · exact wrow_41
  · exact wrow_42
  · exact wrow_43
  · exact wrow_44

end RHClose.BandCertRowsW

#print axioms RHClose.BandCertRowsW.all
