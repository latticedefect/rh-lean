import RHClose.NodeTransform
import RHClose.MomentTable192Data

/-! Kernel checks of moment-table rows 30–44 (15 per module: 45 in one file exceed the `-M6144` guard). -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace RHClose.MomentTable192

open RHClose.NodeTransform RHClose.MomentTable192Data

theorem row_ok_30 : (List.range 90).map (sTab 192 30) = row30 := by decide +kernel

theorem row_ok_31 : (List.range 90).map (sTab 192 31) = row31 := by decide +kernel

theorem row_ok_32 : (List.range 90).map (sTab 192 32) = row32 := by decide +kernel

theorem row_ok_33 : (List.range 90).map (sTab 192 33) = row33 := by decide +kernel

theorem row_ok_34 : (List.range 90).map (sTab 192 34) = row34 := by decide +kernel

theorem row_ok_35 : (List.range 90).map (sTab 192 35) = row35 := by decide +kernel

theorem row_ok_36 : (List.range 90).map (sTab 192 36) = row36 := by decide +kernel

theorem row_ok_37 : (List.range 90).map (sTab 192 37) = row37 := by decide +kernel

theorem row_ok_38 : (List.range 90).map (sTab 192 38) = row38 := by decide +kernel

theorem row_ok_39 : (List.range 90).map (sTab 192 39) = row39 := by decide +kernel

theorem row_ok_40 : (List.range 90).map (sTab 192 40) = row40 := by decide +kernel

theorem row_ok_41 : (List.range 90).map (sTab 192 41) = row41 := by decide +kernel

theorem row_ok_42 : (List.range 90).map (sTab 192 42) = row42 := by decide +kernel

theorem row_ok_43 : (List.range 90).map (sTab 192 43) = row43 := by decide +kernel

theorem row_ok_44 : (List.range 90).map (sTab 192 44) = row44 := by decide +kernel

end RHClose.MomentTable192
