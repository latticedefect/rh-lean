import RHClose.NodeTransform
import RHClose.MomentTable192Data

/-! Kernel checks of moment-table rows 0–14 (15 per module: 45 in one file exceed the `-M6144` guard). -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace RHClose.MomentTable192

open RHClose.NodeTransform RHClose.MomentTable192Data

theorem row_ok_0 : (List.range 90).map (sTab 192 0) = row0 := by decide +kernel

theorem row_ok_1 : (List.range 90).map (sTab 192 1) = row1 := by decide +kernel

theorem row_ok_2 : (List.range 90).map (sTab 192 2) = row2 := by decide +kernel

theorem row_ok_3 : (List.range 90).map (sTab 192 3) = row3 := by decide +kernel

theorem row_ok_4 : (List.range 90).map (sTab 192 4) = row4 := by decide +kernel

theorem row_ok_5 : (List.range 90).map (sTab 192 5) = row5 := by decide +kernel

theorem row_ok_6 : (List.range 90).map (sTab 192 6) = row6 := by decide +kernel

theorem row_ok_7 : (List.range 90).map (sTab 192 7) = row7 := by decide +kernel

theorem row_ok_8 : (List.range 90).map (sTab 192 8) = row8 := by decide +kernel

theorem row_ok_9 : (List.range 90).map (sTab 192 9) = row9 := by decide +kernel

theorem row_ok_10 : (List.range 90).map (sTab 192 10) = row10 := by decide +kernel

theorem row_ok_11 : (List.range 90).map (sTab 192 11) = row11 := by decide +kernel

theorem row_ok_12 : (List.range 90).map (sTab 192 12) = row12 := by decide +kernel

theorem row_ok_13 : (List.range 90).map (sTab 192 13) = row13 := by decide +kernel

theorem row_ok_14 : (List.range 90).map (sTab 192 14) = row14 := by decide +kernel

end RHClose.MomentTable192
