import RHClose.BandTotals.Rows0
import RHClose.BandTotals.Rows1
import RHClose.BandTotals.Rows2
import RHClose.BandTotals.Rows3

/-! Band totals: the row dispatch over the 120 panels. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandTotals

open RHClose.EntryAssembly RHClose.BandTotalsCore

theorem hrow : ∀ p < 120, ∀ i < 45, (rowPairs i).map (fun q => (PCr (recsOf p) q.1 q.2, PRr (recsOf p) q.1 q.2)) = panelRows p i := by
  intro p hp
  interval_cases p
  · exact hrow_000
  · exact hrow_001
  · exact hrow_002
  · exact hrow_003
  · exact hrow_004
  · exact hrow_005
  · exact hrow_006
  · exact hrow_007
  · exact hrow_008
  · exact hrow_009
  · exact hrow_010
  · exact hrow_011
  · exact hrow_012
  · exact hrow_013
  · exact hrow_014
  · exact hrow_015
  · exact hrow_016
  · exact hrow_017
  · exact hrow_018
  · exact hrow_019
  · exact hrow_020
  · exact hrow_021
  · exact hrow_022
  · exact hrow_023
  · exact hrow_024
  · exact hrow_025
  · exact hrow_026
  · exact hrow_027
  · exact hrow_028
  · exact hrow_029
  · exact hrow_030
  · exact hrow_031
  · exact hrow_032
  · exact hrow_033
  · exact hrow_034
  · exact hrow_035
  · exact hrow_036
  · exact hrow_037
  · exact hrow_038
  · exact hrow_039
  · exact hrow_040
  · exact hrow_041
  · exact hrow_042
  · exact hrow_043
  · exact hrow_044
  · exact hrow_045
  · exact hrow_046
  · exact hrow_047
  · exact hrow_048
  · exact hrow_049
  · exact hrow_050
  · exact hrow_051
  · exact hrow_052
  · exact hrow_053
  · exact hrow_054
  · exact hrow_055
  · exact hrow_056
  · exact hrow_057
  · exact hrow_058
  · exact hrow_059
  · exact hrow_060
  · exact hrow_061
  · exact hrow_062
  · exact hrow_063
  · exact hrow_064
  · exact hrow_065
  · exact hrow_066
  · exact hrow_067
  · exact hrow_068
  · exact hrow_069
  · exact hrow_070
  · exact hrow_071
  · exact hrow_072
  · exact hrow_073
  · exact hrow_074
  · exact hrow_075
  · exact hrow_076
  · exact hrow_077
  · exact hrow_078
  · exact hrow_079
  · exact hrow_080
  · exact hrow_081
  · exact hrow_082
  · exact hrow_083
  · exact hrow_084
  · exact hrow_085
  · exact hrow_086
  · exact hrow_087
  · exact hrow_088
  · exact hrow_089
  · exact hrow_090
  · exact hrow_091
  · exact hrow_092
  · exact hrow_093
  · exact hrow_094
  · exact hrow_095
  · exact hrow_096
  · exact hrow_097
  · exact hrow_098
  · exact hrow_099
  · exact hrow_100
  · exact hrow_101
  · exact hrow_102
  · exact hrow_103
  · exact hrow_104
  · exact hrow_105
  · exact hrow_106
  · exact hrow_107
  · exact hrow_108
  · exact hrow_109
  · exact hrow_110
  · exact hrow_111
  · exact hrow_112
  · exact hrow_113
  · exact hrow_114
  · exact hrow_115
  · exact hrow_116
  · exact hrow_117
  · exact hrow_118
  · exact hrow_119

end RHClose.BandTotals

#print axioms RHClose.BandTotals.hrow

