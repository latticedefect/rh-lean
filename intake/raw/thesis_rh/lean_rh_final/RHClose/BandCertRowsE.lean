import Mathlib.Tactic.IntervalCases
import RHClose.IntMatrixCheck
import RHClose.BandCertData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandCertRowsE

open RHClose.IntMatrixCheck RHClose.BandCertData

theorem erow_0 : E.getD 0 [] = WabsT.map (dot ((absRows VT).getD 0 [])) := by decide +kernel
theorem erow_1 : E.getD 1 [] = WabsT.map (dot ((absRows VT).getD 1 [])) := by decide +kernel
theorem erow_2 : E.getD 2 [] = WabsT.map (dot ((absRows VT).getD 2 [])) := by decide +kernel
theorem erow_3 : E.getD 3 [] = WabsT.map (dot ((absRows VT).getD 3 [])) := by decide +kernel
theorem erow_4 : E.getD 4 [] = WabsT.map (dot ((absRows VT).getD 4 [])) := by decide +kernel
theorem erow_5 : E.getD 5 [] = WabsT.map (dot ((absRows VT).getD 5 [])) := by decide +kernel
theorem erow_6 : E.getD 6 [] = WabsT.map (dot ((absRows VT).getD 6 [])) := by decide +kernel
theorem erow_7 : E.getD 7 [] = WabsT.map (dot ((absRows VT).getD 7 [])) := by decide +kernel
theorem erow_8 : E.getD 8 [] = WabsT.map (dot ((absRows VT).getD 8 [])) := by decide +kernel
theorem erow_9 : E.getD 9 [] = WabsT.map (dot ((absRows VT).getD 9 [])) := by decide +kernel
theorem erow_10 : E.getD 10 [] = WabsT.map (dot ((absRows VT).getD 10 [])) := by decide +kernel
theorem erow_11 : E.getD 11 [] = WabsT.map (dot ((absRows VT).getD 11 [])) := by decide +kernel
theorem erow_12 : E.getD 12 [] = WabsT.map (dot ((absRows VT).getD 12 [])) := by decide +kernel
theorem erow_13 : E.getD 13 [] = WabsT.map (dot ((absRows VT).getD 13 [])) := by decide +kernel
theorem erow_14 : E.getD 14 [] = WabsT.map (dot ((absRows VT).getD 14 [])) := by decide +kernel
theorem erow_15 : E.getD 15 [] = WabsT.map (dot ((absRows VT).getD 15 [])) := by decide +kernel
theorem erow_16 : E.getD 16 [] = WabsT.map (dot ((absRows VT).getD 16 [])) := by decide +kernel
theorem erow_17 : E.getD 17 [] = WabsT.map (dot ((absRows VT).getD 17 [])) := by decide +kernel
theorem erow_18 : E.getD 18 [] = WabsT.map (dot ((absRows VT).getD 18 [])) := by decide +kernel
theorem erow_19 : E.getD 19 [] = WabsT.map (dot ((absRows VT).getD 19 [])) := by decide +kernel
theorem erow_20 : E.getD 20 [] = WabsT.map (dot ((absRows VT).getD 20 [])) := by decide +kernel
theorem erow_21 : E.getD 21 [] = WabsT.map (dot ((absRows VT).getD 21 [])) := by decide +kernel
theorem erow_22 : E.getD 22 [] = WabsT.map (dot ((absRows VT).getD 22 [])) := by decide +kernel
theorem erow_23 : E.getD 23 [] = WabsT.map (dot ((absRows VT).getD 23 [])) := by decide +kernel
theorem erow_24 : E.getD 24 [] = WabsT.map (dot ((absRows VT).getD 24 [])) := by decide +kernel
theorem erow_25 : E.getD 25 [] = WabsT.map (dot ((absRows VT).getD 25 [])) := by decide +kernel
theorem erow_26 : E.getD 26 [] = WabsT.map (dot ((absRows VT).getD 26 [])) := by decide +kernel
theorem erow_27 : E.getD 27 [] = WabsT.map (dot ((absRows VT).getD 27 [])) := by decide +kernel
theorem erow_28 : E.getD 28 [] = WabsT.map (dot ((absRows VT).getD 28 [])) := by decide +kernel
theorem erow_29 : E.getD 29 [] = WabsT.map (dot ((absRows VT).getD 29 [])) := by decide +kernel
theorem erow_30 : E.getD 30 [] = WabsT.map (dot ((absRows VT).getD 30 [])) := by decide +kernel
theorem erow_31 : E.getD 31 [] = WabsT.map (dot ((absRows VT).getD 31 [])) := by decide +kernel
theorem erow_32 : E.getD 32 [] = WabsT.map (dot ((absRows VT).getD 32 [])) := by decide +kernel
theorem erow_33 : E.getD 33 [] = WabsT.map (dot ((absRows VT).getD 33 [])) := by decide +kernel
theorem erow_34 : E.getD 34 [] = WabsT.map (dot ((absRows VT).getD 34 [])) := by decide +kernel
theorem erow_35 : E.getD 35 [] = WabsT.map (dot ((absRows VT).getD 35 [])) := by decide +kernel
theorem erow_36 : E.getD 36 [] = WabsT.map (dot ((absRows VT).getD 36 [])) := by decide +kernel
theorem erow_37 : E.getD 37 [] = WabsT.map (dot ((absRows VT).getD 37 [])) := by decide +kernel
theorem erow_38 : E.getD 38 [] = WabsT.map (dot ((absRows VT).getD 38 [])) := by decide +kernel
theorem erow_39 : E.getD 39 [] = WabsT.map (dot ((absRows VT).getD 39 [])) := by decide +kernel
theorem erow_40 : E.getD 40 [] = WabsT.map (dot ((absRows VT).getD 40 [])) := by decide +kernel
theorem erow_41 : E.getD 41 [] = WabsT.map (dot ((absRows VT).getD 41 [])) := by decide +kernel
theorem erow_42 : E.getD 42 [] = WabsT.map (dot ((absRows VT).getD 42 [])) := by decide +kernel
theorem erow_43 : E.getD 43 [] = WabsT.map (dot ((absRows VT).getD 43 [])) := by decide +kernel
theorem erow_44 : E.getD 44 [] = WabsT.map (dot ((absRows VT).getD 44 [])) := by decide +kernel

theorem all : ∀ i : Fin 45, E.getD i [] = WabsT.map (dot ((absRows VT).getD i [])) := by
  intro ⟨i, hi⟩
  interval_cases i
  · exact erow_0
  · exact erow_1
  · exact erow_2
  · exact erow_3
  · exact erow_4
  · exact erow_5
  · exact erow_6
  · exact erow_7
  · exact erow_8
  · exact erow_9
  · exact erow_10
  · exact erow_11
  · exact erow_12
  · exact erow_13
  · exact erow_14
  · exact erow_15
  · exact erow_16
  · exact erow_17
  · exact erow_18
  · exact erow_19
  · exact erow_20
  · exact erow_21
  · exact erow_22
  · exact erow_23
  · exact erow_24
  · exact erow_25
  · exact erow_26
  · exact erow_27
  · exact erow_28
  · exact erow_29
  · exact erow_30
  · exact erow_31
  · exact erow_32
  · exact erow_33
  · exact erow_34
  · exact erow_35
  · exact erow_36
  · exact erow_37
  · exact erow_38
  · exact erow_39
  · exact erow_40
  · exact erow_41
  · exact erow_42
  · exact erow_43
  · exact erow_44

end RHClose.BandCertRowsE

#print axioms RHClose.BandCertRowsE.all
