import RHClose.NodeTransform
import RHClose.MomentTable192Data

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open RHClose.NodeTransform RHClose.MomentTable192Data

theorem b0 : (List.range 90).map (sTab 192 0) = row0 := by decide +kernel
theorem b1 : (List.range 90).map (sTab 192 1) = row1 := by decide +kernel
theorem b44 : (List.range 90).map (sTab 192 44) = row44 := by decide +kernel
