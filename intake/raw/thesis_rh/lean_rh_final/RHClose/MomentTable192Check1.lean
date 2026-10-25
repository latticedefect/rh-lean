import RHClose.NodeTransform
import RHClose.MomentTable192Data

/-! Kernel checks of moment-table rows 15–29 (15 per module: 45 in one file exceed the `-M6144` guard). -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace RHClose.MomentTable192

open RHClose.NodeTransform RHClose.MomentTable192Data

theorem row_ok_15 : (List.range 90).map (sTab 192 15) = row15 := by decide +kernel

theorem row_ok_16 : (List.range 90).map (sTab 192 16) = row16 := by decide +kernel

theorem row_ok_17 : (List.range 90).map (sTab 192 17) = row17 := by decide +kernel

theorem row_ok_18 : (List.range 90).map (sTab 192 18) = row18 := by decide +kernel

theorem row_ok_19 : (List.range 90).map (sTab 192 19) = row19 := by decide +kernel

theorem row_ok_20 : (List.range 90).map (sTab 192 20) = row20 := by decide +kernel

theorem row_ok_21 : (List.range 90).map (sTab 192 21) = row21 := by decide +kernel

theorem row_ok_22 : (List.range 90).map (sTab 192 22) = row22 := by decide +kernel

theorem row_ok_23 : (List.range 90).map (sTab 192 23) = row23 := by decide +kernel

theorem row_ok_24 : (List.range 90).map (sTab 192 24) = row24 := by decide +kernel

theorem row_ok_25 : (List.range 90).map (sTab 192 25) = row25 := by decide +kernel

theorem row_ok_26 : (List.range 90).map (sTab 192 26) = row26 := by decide +kernel

theorem row_ok_27 : (List.range 90).map (sTab 192 27) = row27 := by decide +kernel

theorem row_ok_28 : (List.range 90).map (sTab 192 28) = row28 := by decide +kernel

theorem row_ok_29 : (List.range 90).map (sTab 192 29) = row29 := by decide +kernel

end RHClose.MomentTable192
