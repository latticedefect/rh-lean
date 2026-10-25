import RHClose.BandTotals.Defs

/-! Band totals: the summed rows 0–14, each by the kernel. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandTotals

open RHClose.EntryAssembly RHClose.BandTotalsCore

theorem tot_ok_0 : sumOver (fun p => panelRows p 0) 120 (45 - 0) = totRows.getD 0 [] := by decide +kernel
theorem tot_ok_1 : sumOver (fun p => panelRows p 1) 120 (45 - 1) = totRows.getD 1 [] := by decide +kernel
theorem tot_ok_2 : sumOver (fun p => panelRows p 2) 120 (45 - 2) = totRows.getD 2 [] := by decide +kernel
theorem tot_ok_3 : sumOver (fun p => panelRows p 3) 120 (45 - 3) = totRows.getD 3 [] := by decide +kernel
theorem tot_ok_4 : sumOver (fun p => panelRows p 4) 120 (45 - 4) = totRows.getD 4 [] := by decide +kernel
theorem tot_ok_5 : sumOver (fun p => panelRows p 5) 120 (45 - 5) = totRows.getD 5 [] := by decide +kernel
theorem tot_ok_6 : sumOver (fun p => panelRows p 6) 120 (45 - 6) = totRows.getD 6 [] := by decide +kernel
theorem tot_ok_7 : sumOver (fun p => panelRows p 7) 120 (45 - 7) = totRows.getD 7 [] := by decide +kernel
theorem tot_ok_8 : sumOver (fun p => panelRows p 8) 120 (45 - 8) = totRows.getD 8 [] := by decide +kernel
theorem tot_ok_9 : sumOver (fun p => panelRows p 9) 120 (45 - 9) = totRows.getD 9 [] := by decide +kernel
theorem tot_ok_10 : sumOver (fun p => panelRows p 10) 120 (45 - 10) = totRows.getD 10 [] := by decide +kernel
theorem tot_ok_11 : sumOver (fun p => panelRows p 11) 120 (45 - 11) = totRows.getD 11 [] := by decide +kernel
theorem tot_ok_12 : sumOver (fun p => panelRows p 12) 120 (45 - 12) = totRows.getD 12 [] := by decide +kernel
theorem tot_ok_13 : sumOver (fun p => panelRows p 13) 120 (45 - 13) = totRows.getD 13 [] := by decide +kernel
theorem tot_ok_14 : sumOver (fun p => panelRows p 14) 120 (45 - 14) = totRows.getD 14 [] := by decide +kernel

end RHClose.BandTotals

#print axioms RHClose.BandTotals.tot_ok_14

