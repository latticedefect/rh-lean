import RHClose.BandTotals.Defs
import RHClose.BandPanels.C000
import RHClose.BandPanels.C001
import RHClose.BandPanels.C002
import RHClose.BandPanels.C003
import RHClose.BandPanels.C004
import RHClose.BandPanels.C005
import RHClose.BandPanels.C006
import RHClose.BandPanels.C007
import RHClose.BandPanels.C008
import RHClose.BandPanels.C009
import RHClose.BandPanels.C010
import RHClose.BandPanels.C011
import RHClose.BandPanels.C012
import RHClose.BandPanels.C013
import RHClose.BandPanels.C014
import RHClose.BandPanels.C015
import RHClose.BandPanels.C016
import RHClose.BandPanels.C017
import RHClose.BandPanels.C018
import RHClose.BandPanels.C019
import RHClose.BandPanels.C020
import RHClose.BandPanels.C021
import RHClose.BandPanels.C022
import RHClose.BandPanels.C023
import RHClose.BandPanels.C024
import RHClose.BandPanels.C025
import RHClose.BandPanels.C026
import RHClose.BandPanels.C027
import RHClose.BandPanels.C028
import RHClose.BandPanels.C029
import RHClose.BandPanels.C030
import RHClose.BandPanels.C031
import RHClose.BandPanels.C032
import RHClose.BandPanels.C033
import RHClose.BandPanels.C034
import RHClose.BandPanels.C035
import RHClose.BandPanels.C036
import RHClose.BandPanels.C037
import RHClose.BandPanels.C038
import RHClose.BandPanels.C039
import RHClose.BandPanels.C040
import RHClose.BandPanels.C041
import RHClose.BandPanels.C042
import RHClose.BandPanels.C043
import RHClose.BandPanels.C044
import RHClose.BandPanels.C045
import RHClose.BandPanels.C046
import RHClose.BandPanels.C047
import RHClose.BandPanels.C048
import RHClose.BandPanels.C049
import RHClose.BandPanels.C050
import RHClose.BandPanels.C051
import RHClose.BandPanels.C052
import RHClose.BandPanels.C053
import RHClose.BandPanels.C054
import RHClose.BandPanels.C055
import RHClose.BandPanels.C056
import RHClose.BandPanels.C057
import RHClose.BandPanels.C058
import RHClose.BandPanels.C059
import RHClose.BandPanels.C060
import RHClose.BandPanels.C061
import RHClose.BandPanels.C062
import RHClose.BandPanels.C063
import RHClose.BandPanels.C064
import RHClose.BandPanels.C065
import RHClose.BandPanels.C066
import RHClose.BandPanels.C067
import RHClose.BandPanels.C068
import RHClose.BandPanels.C069
import RHClose.BandPanels.C070
import RHClose.BandPanels.C071
import RHClose.BandPanels.C072
import RHClose.BandPanels.C073
import RHClose.BandPanels.C074
import RHClose.BandPanels.C075
import RHClose.BandPanels.C076
import RHClose.BandPanels.C077
import RHClose.BandPanels.C078
import RHClose.BandPanels.C079
import RHClose.BandPanels.C080
import RHClose.BandPanels.C081
import RHClose.BandPanels.C082
import RHClose.BandPanels.C083
import RHClose.BandPanels.C084
import RHClose.BandPanels.C085
import RHClose.BandPanels.C086
import RHClose.BandPanels.C087
import RHClose.BandPanels.C088
import RHClose.BandPanels.C089
import RHClose.BandPanels.C090
import RHClose.BandPanels.C091
import RHClose.BandPanels.C092
import RHClose.BandPanels.C093
import RHClose.BandPanels.C094
import RHClose.BandPanels.C095
import RHClose.BandPanels.C096
import RHClose.BandPanels.C097
import RHClose.BandPanels.C098
import RHClose.BandPanels.C099
import RHClose.BandPanels.C100
import RHClose.BandPanels.C101
import RHClose.BandPanels.C102
import RHClose.BandPanels.C103
import RHClose.BandPanels.C104
import RHClose.BandPanels.C105
import RHClose.BandPanels.C106
import RHClose.BandPanels.C107
import RHClose.BandPanels.C108
import RHClose.BandPanels.C109
import RHClose.BandPanels.C110
import RHClose.BandPanels.C111
import RHClose.BandPanels.C112
import RHClose.BandPanels.C113
import RHClose.BandPanels.C114
import RHClose.BandPanels.C115
import RHClose.BandPanels.C116
import RHClose.BandPanels.C117
import RHClose.BandPanels.C118
import RHClose.BandPanels.C119

/-! Band totals: the node-record dispatch over the 120 panels. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace RHClose.BandTotals

open RHClose.EntryAssembly RHClose.BandTotalsCore

theorem hrecs : ∀ p < 120, ∀ j < 18, nodeRec p j = (recsOf p).getD j default := by
  intro p hp
  interval_cases p
  · exact RHClose.BandPanels.P000.recs_ok
  · exact RHClose.BandPanels.P001.recs_ok
  · exact RHClose.BandPanels.P002.recs_ok
  · exact RHClose.BandPanels.P003.recs_ok
  · exact RHClose.BandPanels.P004.recs_ok
  · exact RHClose.BandPanels.P005.recs_ok
  · exact RHClose.BandPanels.P006.recs_ok
  · exact RHClose.BandPanels.P007.recs_ok
  · exact RHClose.BandPanels.P008.recs_ok
  · exact RHClose.BandPanels.P009.recs_ok
  · exact RHClose.BandPanels.P010.recs_ok
  · exact RHClose.BandPanels.P011.recs_ok
  · exact RHClose.BandPanels.P012.recs_ok
  · exact RHClose.BandPanels.P013.recs_ok
  · exact RHClose.BandPanels.P014.recs_ok
  · exact RHClose.BandPanels.P015.recs_ok
  · exact RHClose.BandPanels.P016.recs_ok
  · exact RHClose.BandPanels.P017.recs_ok
  · exact RHClose.BandPanels.P018.recs_ok
  · exact RHClose.BandPanels.P019.recs_ok
  · exact RHClose.BandPanels.P020.recs_ok
  · exact RHClose.BandPanels.P021.recs_ok
  · exact RHClose.BandPanels.P022.recs_ok
  · exact RHClose.BandPanels.P023.recs_ok
  · exact RHClose.BandPanels.P024.recs_ok
  · exact RHClose.BandPanels.P025.recs_ok
  · exact RHClose.BandPanels.P026.recs_ok
  · exact RHClose.BandPanels.P027.recs_ok
  · exact RHClose.BandPanels.P028.recs_ok
  · exact RHClose.BandPanels.P029.recs_ok
  · exact RHClose.BandPanels.P030.recs_ok
  · exact RHClose.BandPanels.P031.recs_ok
  · exact RHClose.BandPanels.P032.recs_ok
  · exact RHClose.BandPanels.P033.recs_ok
  · exact RHClose.BandPanels.P034.recs_ok
  · exact RHClose.BandPanels.P035.recs_ok
  · exact RHClose.BandPanels.P036.recs_ok
  · exact RHClose.BandPanels.P037.recs_ok
  · exact RHClose.BandPanels.P038.recs_ok
  · exact RHClose.BandPanels.P039.recs_ok
  · exact RHClose.BandPanels.P040.recs_ok
  · exact RHClose.BandPanels.P041.recs_ok
  · exact RHClose.BandPanels.P042.recs_ok
  · exact RHClose.BandPanels.P043.recs_ok
  · exact RHClose.BandPanels.P044.recs_ok
  · exact RHClose.BandPanels.P045.recs_ok
  · exact RHClose.BandPanels.P046.recs_ok
  · exact RHClose.BandPanels.P047.recs_ok
  · exact RHClose.BandPanels.P048.recs_ok
  · exact RHClose.BandPanels.P049.recs_ok
  · exact RHClose.BandPanels.P050.recs_ok
  · exact RHClose.BandPanels.P051.recs_ok
  · exact RHClose.BandPanels.P052.recs_ok
  · exact RHClose.BandPanels.P053.recs_ok
  · exact RHClose.BandPanels.P054.recs_ok
  · exact RHClose.BandPanels.P055.recs_ok
  · exact RHClose.BandPanels.P056.recs_ok
  · exact RHClose.BandPanels.P057.recs_ok
  · exact RHClose.BandPanels.P058.recs_ok
  · exact RHClose.BandPanels.P059.recs_ok
  · exact RHClose.BandPanels.P060.recs_ok
  · exact RHClose.BandPanels.P061.recs_ok
  · exact RHClose.BandPanels.P062.recs_ok
  · exact RHClose.BandPanels.P063.recs_ok
  · exact RHClose.BandPanels.P064.recs_ok
  · exact RHClose.BandPanels.P065.recs_ok
  · exact RHClose.BandPanels.P066.recs_ok
  · exact RHClose.BandPanels.P067.recs_ok
  · exact RHClose.BandPanels.P068.recs_ok
  · exact RHClose.BandPanels.P069.recs_ok
  · exact RHClose.BandPanels.P070.recs_ok
  · exact RHClose.BandPanels.P071.recs_ok
  · exact RHClose.BandPanels.P072.recs_ok
  · exact RHClose.BandPanels.P073.recs_ok
  · exact RHClose.BandPanels.P074.recs_ok
  · exact RHClose.BandPanels.P075.recs_ok
  · exact RHClose.BandPanels.P076.recs_ok
  · exact RHClose.BandPanels.P077.recs_ok
  · exact RHClose.BandPanels.P078.recs_ok
  · exact RHClose.BandPanels.P079.recs_ok
  · exact RHClose.BandPanels.P080.recs_ok
  · exact RHClose.BandPanels.P081.recs_ok
  · exact RHClose.BandPanels.P082.recs_ok
  · exact RHClose.BandPanels.P083.recs_ok
  · exact RHClose.BandPanels.P084.recs_ok
  · exact RHClose.BandPanels.P085.recs_ok
  · exact RHClose.BandPanels.P086.recs_ok
  · exact RHClose.BandPanels.P087.recs_ok
  · exact RHClose.BandPanels.P088.recs_ok
  · exact RHClose.BandPanels.P089.recs_ok
  · exact RHClose.BandPanels.P090.recs_ok
  · exact RHClose.BandPanels.P091.recs_ok
  · exact RHClose.BandPanels.P092.recs_ok
  · exact RHClose.BandPanels.P093.recs_ok
  · exact RHClose.BandPanels.P094.recs_ok
  · exact RHClose.BandPanels.P095.recs_ok
  · exact RHClose.BandPanels.P096.recs_ok
  · exact RHClose.BandPanels.P097.recs_ok
  · exact RHClose.BandPanels.P098.recs_ok
  · exact RHClose.BandPanels.P099.recs_ok
  · exact RHClose.BandPanels.P100.recs_ok
  · exact RHClose.BandPanels.P101.recs_ok
  · exact RHClose.BandPanels.P102.recs_ok
  · exact RHClose.BandPanels.P103.recs_ok
  · exact RHClose.BandPanels.P104.recs_ok
  · exact RHClose.BandPanels.P105.recs_ok
  · exact RHClose.BandPanels.P106.recs_ok
  · exact RHClose.BandPanels.P107.recs_ok
  · exact RHClose.BandPanels.P108.recs_ok
  · exact RHClose.BandPanels.P109.recs_ok
  · exact RHClose.BandPanels.P110.recs_ok
  · exact RHClose.BandPanels.P111.recs_ok
  · exact RHClose.BandPanels.P112.recs_ok
  · exact RHClose.BandPanels.P113.recs_ok
  · exact RHClose.BandPanels.P114.recs_ok
  · exact RHClose.BandPanels.P115.recs_ok
  · exact RHClose.BandPanels.P116.recs_ok
  · exact RHClose.BandPanels.P117.recs_ok
  · exact RHClose.BandPanels.P118.recs_ok
  · exact RHClose.BandPanels.P119.recs_ok

end RHClose.BandTotals

#print axioms RHClose.BandTotals.hrecs

