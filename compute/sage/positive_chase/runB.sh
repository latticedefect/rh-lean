#!/bin/sh
cd "$(dirname "$0")"
run() { nice -n 10 sage pB_rows.sage $1 $2 > rows_$1.log 2>&1; }
run 167 12000 & run 1013 12000 & run 1019 12000 & wait
run 1049 12000 & run 1061 12000 & run 1091 12000 & wait
run 1097 12000 & run 1103 12000 & run 1109 12000 & wait
run 1151 12000 & run 1163 12000 & run 1181 12000 & wait
run 1187 12000 & run 1193 12000 & run 1283 12000 & wait
run 1361 12000 & run 1889 12000 & run 5003 7560 & wait
echo ALLDONE > runB.done
