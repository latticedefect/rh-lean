import RHClose.BandTotals.Defs

/-! Band totals: the summed rows 30–44, each by the kernel. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandTotals

open RHClose.EntryAssembly RHClose.BandTotalsCore

theorem tot_ok_30 : sumOver (fun p => panelRows p 30) 120 (45 - 30) = totRows.getD 30 [] := by decide +kernel
theorem tot_ok_31 : sumOver (fun p => panelRows p 31) 120 (45 - 31) = totRows.getD 31 [] := by decide +kernel
theorem tot_ok_32 : sumOver (fun p => panelRows p 32) 120 (45 - 32) = totRows.getD 32 [] := by decide +kernel
theorem tot_ok_33 : sumOver (fun p => panelRows p 33) 120 (45 - 33) = totRows.getD 33 [] := by decide +kernel
theorem tot_ok_34 : sumOver (fun p => panelRows p 34) 120 (45 - 34) = totRows.getD 34 [] := by decide +kernel
theorem tot_ok_35 : sumOver (fun p => panelRows p 35) 120 (45 - 35) = totRows.getD 35 [] := by decide +kernel
theorem tot_ok_36 : sumOver (fun p => panelRows p 36) 120 (45 - 36) = totRows.getD 36 [] := by decide +kernel
theorem tot_ok_37 : sumOver (fun p => panelRows p 37) 120 (45 - 37) = totRows.getD 37 [] := by decide +kernel
theorem tot_ok_38 : sumOver (fun p => panelRows p 38) 120 (45 - 38) = totRows.getD 38 [] := by decide +kernel
theorem tot_ok_39 : sumOver (fun p => panelRows p 39) 120 (45 - 39) = totRows.getD 39 [] := by decide +kernel
theorem tot_ok_40 : sumOver (fun p => panelRows p 40) 120 (45 - 40) = totRows.getD 40 [] := by decide +kernel
theorem tot_ok_41 : sumOver (fun p => panelRows p 41) 120 (45 - 41) = totRows.getD 41 [] := by decide +kernel
theorem tot_ok_42 : sumOver (fun p => panelRows p 42) 120 (45 - 42) = totRows.getD 42 [] := by decide +kernel
theorem tot_ok_43 : sumOver (fun p => panelRows p 43) 120 (45 - 43) = totRows.getD 43 [] := by decide +kernel
theorem tot_ok_44 : sumOver (fun p => panelRows p 44) 120 (45 - 44) = totRows.getD 44 [] := by decide +kernel

end RHClose.BandTotals

#print axioms RHClose.BandTotals.tot_ok_44

