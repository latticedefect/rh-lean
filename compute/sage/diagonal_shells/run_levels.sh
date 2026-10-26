#!/bin/sh
# exp_diagonal_shells: sl_build.sage (copied unchanged from exp_shell_lattice) at JM = 100, 2 workers
cd "$(dirname "$0")"
run() { /usr/bin/time -p sage sl_build.sage $1 100 > sl_build_$1.log 2>&1; }
run 167 & run 1013 & wait
run 5003 & run 20021 & wait
for pair in "1019 1049" "1061 1091" "1097 1103" "1109 1151" "1163 1181" "1187 1193" "1283 1361" "1889"; do
  set -- $pair; if [ -n "$2" ]; then run $1 & run $2 & wait; else run $1; fi
done
