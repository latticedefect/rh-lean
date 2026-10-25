import RHClose.EntryAssembly
import RHClose.BandPanels.D000

/-! Probe (2026-09-27): panel 0's 1 035 rounded sums from the literal records alone. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

open RHClose.EntryAssembly RHClose.BandPanels.P000

theorem sums_ok : pairs.map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = sums := by decide +kernel
