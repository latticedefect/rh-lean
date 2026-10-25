import RHClose.EntryAssembly
import RHClose.BandPanels.D109

/-! Band panel 109: the kernel re-derives its 18 node records and its 1 035 rounded sums. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandPanels.P109

open RHClose.EntryAssembly

theorem node_0 : nodeRec 109 0 = r0 := by decide +kernel

theorem node_1 : nodeRec 109 1 = r1 := by decide +kernel

theorem node_2 : nodeRec 109 2 = r2 := by decide +kernel

theorem node_3 : nodeRec 109 3 = r3 := by decide +kernel

theorem node_4 : nodeRec 109 4 = r4 := by decide +kernel

theorem node_5 : nodeRec 109 5 = r5 := by decide +kernel

theorem node_6 : nodeRec 109 6 = r6 := by decide +kernel

theorem node_7 : nodeRec 109 7 = r7 := by decide +kernel

theorem node_8 : nodeRec 109 8 = r8 := by decide +kernel

theorem node_9 : nodeRec 109 9 = r9 := by decide +kernel

theorem node_10 : nodeRec 109 10 = r10 := by decide +kernel

theorem node_11 : nodeRec 109 11 = r11 := by decide +kernel

theorem node_12 : nodeRec 109 12 = r12 := by decide +kernel

theorem node_13 : nodeRec 109 13 = r13 := by decide +kernel

theorem node_14 : nodeRec 109 14 = r14 := by decide +kernel

theorem node_15 : nodeRec 109 15 = r15 := by decide +kernel

theorem node_16 : nodeRec 109 16 = r16 := by decide +kernel

theorem node_17 : nodeRec 109 17 = r17 := by decide +kernel

theorem recs_ok : ∀ j < 18, nodeRec 109 j = recs.getD j default := by
  intro j hj
  interval_cases j
  · exact node_0
  · exact node_1
  · exact node_2
  · exact node_3
  · exact node_4
  · exact node_5
  · exact node_6
  · exact node_7
  · exact node_8
  · exact node_9
  · exact node_10
  · exact node_11
  · exact node_12
  · exact node_13
  · exact node_14
  · exact node_15
  · exact node_16
  · exact node_17

theorem rowok_0 : (rowPairs 0).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row0 := by decide +kernel

theorem rowok_1 : (rowPairs 1).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row1 := by decide +kernel

theorem rowok_2 : (rowPairs 2).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row2 := by decide +kernel

theorem rowok_3 : (rowPairs 3).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row3 := by decide +kernel

theorem rowok_4 : (rowPairs 4).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row4 := by decide +kernel

theorem rowok_5 : (rowPairs 5).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row5 := by decide +kernel

theorem rowok_6 : (rowPairs 6).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row6 := by decide +kernel

theorem rowok_7 : (rowPairs 7).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row7 := by decide +kernel

theorem rowok_8 : (rowPairs 8).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row8 := by decide +kernel

theorem rowok_9 : (rowPairs 9).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row9 := by decide +kernel

theorem rowok_10 : (rowPairs 10).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row10 := by decide +kernel

theorem rowok_11 : (rowPairs 11).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row11 := by decide +kernel

theorem rowok_12 : (rowPairs 12).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row12 := by decide +kernel

theorem rowok_13 : (rowPairs 13).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row13 := by decide +kernel

theorem rowok_14 : (rowPairs 14).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row14 := by decide +kernel

theorem rowok_15 : (rowPairs 15).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row15 := by decide +kernel

theorem rowok_16 : (rowPairs 16).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row16 := by decide +kernel

theorem rowok_17 : (rowPairs 17).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row17 := by decide +kernel

theorem rowok_18 : (rowPairs 18).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row18 := by decide +kernel

theorem rowok_19 : (rowPairs 19).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row19 := by decide +kernel

theorem rowok_20 : (rowPairs 20).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row20 := by decide +kernel

theorem rowok_21 : (rowPairs 21).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row21 := by decide +kernel

theorem rowok_22 : (rowPairs 22).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row22 := by decide +kernel

theorem rowok_23 : (rowPairs 23).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row23 := by decide +kernel

theorem rowok_24 : (rowPairs 24).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row24 := by decide +kernel

theorem rowok_25 : (rowPairs 25).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row25 := by decide +kernel

theorem rowok_26 : (rowPairs 26).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row26 := by decide +kernel

theorem rowok_27 : (rowPairs 27).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row27 := by decide +kernel

theorem rowok_28 : (rowPairs 28).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row28 := by decide +kernel

theorem rowok_29 : (rowPairs 29).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row29 := by decide +kernel

theorem rowok_30 : (rowPairs 30).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row30 := by decide +kernel

theorem rowok_31 : (rowPairs 31).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row31 := by decide +kernel

theorem rowok_32 : (rowPairs 32).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row32 := by decide +kernel

theorem rowok_33 : (rowPairs 33).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row33 := by decide +kernel

theorem rowok_34 : (rowPairs 34).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row34 := by decide +kernel

theorem rowok_35 : (rowPairs 35).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row35 := by decide +kernel

theorem rowok_36 : (rowPairs 36).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row36 := by decide +kernel

theorem rowok_37 : (rowPairs 37).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row37 := by decide +kernel

theorem rowok_38 : (rowPairs 38).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row38 := by decide +kernel

theorem rowok_39 : (rowPairs 39).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row39 := by decide +kernel

theorem rowok_40 : (rowPairs 40).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row40 := by decide +kernel

theorem rowok_41 : (rowPairs 41).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row41 := by decide +kernel

theorem rowok_42 : (rowPairs 42).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row42 := by decide +kernel

theorem rowok_43 : (rowPairs 43).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row43 := by decide +kernel

theorem rowok_44 : (rowPairs 44).map (fun q => (PCr recs q.1 q.2, PRr recs q.1 q.2)) = row44 := by decide +kernel

end RHClose.BandPanels.P109
