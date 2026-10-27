#!/bin/sh
# extend the class-level rows to n = 200000 (same construction and gates; n <= 12000 unchanged) for Q^(X) at X = 2.5, 3
cd "$(dirname "$0")"
for p in 1013 1019 1049 1061 1097 1103 1109 1151 1163 1181 1187 1193 1283 1361 1889; do
  cp rows_$p.npz rows_${p}_n12000.npz; nice -n 10 sage pB_rows.sage $p 200000 > rows_${p}_ext.log 2>&1
done
echo done > runRext.done
