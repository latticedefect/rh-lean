#!/bin/sh
# exact shell tables at the measured levels (2 at a time)
cd "$(dirname "$0")"
run() { /usr/bin/time -p sage sl_build.sage $1 $2 > sl_build_$1.log 2>&1; }
run 167 150 & run 1013 100 & wait
run 5003 60 & run 10007 50 & wait
run 20021 40 & run 50021 40 & wait
run 100019 40 & run 29033 40 & wait
run 29123 40 & run 29147 40 & wait
run 29201 40 & run 29231 40 & wait
run 29303 40
