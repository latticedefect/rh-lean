import RHClose.BandTotals.Defs

/-! Band totals: the summed rows 15–29, each by the kernel. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandTotals

open RHClose.EntryAssembly RHClose.BandTotalsCore

theorem tot_ok_15 : sumOver (fun p => panelRows p 15) 120 (45 - 15) = totRows.getD 15 [] := by decide +kernel
theorem tot_ok_16 : sumOver (fun p => panelRows p 16) 120 (45 - 16) = totRows.getD 16 [] := by decide +kernel
theorem tot_ok_17 : sumOver (fun p => panelRows p 17) 120 (45 - 17) = totRows.getD 17 [] := by decide +kernel
theorem tot_ok_18 : sumOver (fun p => panelRows p 18) 120 (45 - 18) = totRows.getD 18 [] := by decide +kernel
theorem tot_ok_19 : sumOver (fun p => panelRows p 19) 120 (45 - 19) = totRows.getD 19 [] := by decide +kernel
theorem tot_ok_20 : sumOver (fun p => panelRows p 20) 120 (45 - 20) = totRows.getD 20 [] := by decide +kernel
theorem tot_ok_21 : sumOver (fun p => panelRows p 21) 120 (45 - 21) = totRows.getD 21 [] := by decide +kernel
theorem tot_ok_22 : sumOver (fun p => panelRows p 22) 120 (45 - 22) = totRows.getD 22 [] := by decide +kernel
theorem tot_ok_23 : sumOver (fun p => panelRows p 23) 120 (45 - 23) = totRows.getD 23 [] := by decide +kernel
theorem tot_ok_24 : sumOver (fun p => panelRows p 24) 120 (45 - 24) = totRows.getD 24 [] := by decide +kernel
theorem tot_ok_25 : sumOver (fun p => panelRows p 25) 120 (45 - 25) = totRows.getD 25 [] := by decide +kernel
theorem tot_ok_26 : sumOver (fun p => panelRows p 26) 120 (45 - 26) = totRows.getD 26 [] := by decide +kernel
theorem tot_ok_27 : sumOver (fun p => panelRows p 27) 120 (45 - 27) = totRows.getD 27 [] := by decide +kernel
theorem tot_ok_28 : sumOver (fun p => panelRows p 28) 120 (45 - 28) = totRows.getD 28 [] := by decide +kernel
theorem tot_ok_29 : sumOver (fun p => panelRows p 29) 120 (45 - 29) = totRows.getD 29 [] := by decide +kernel

end RHClose.BandTotals

#print axioms RHClose.BandTotals.tot_ok_29

