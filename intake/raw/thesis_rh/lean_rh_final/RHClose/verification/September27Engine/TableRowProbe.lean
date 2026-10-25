import RHClose.NodeTransform
import RHClose.verification.September27Engine.SRows192

/-! Kernel-cost probe (2026-09-27): the heaviest moment-table row, `sTab 192 44 m` for `m < 90`, against its literal. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open RHClose.NodeTransform RHClose.Verification.September27Engine

theorem row44_ok : (List.range 90).map (sTab 192 44) = SRows192.row44 := by decide +kernel

#print axioms row44_ok
