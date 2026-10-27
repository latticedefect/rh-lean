#!/bin/sh
cd "$(dirname "$0")"
nice -n 10 sage -python pC.py 5003 0.25,0.5,1 3.5,4,5,6,8 > pC_5003.log 2>&1 &
nice -n 10 sage -python pC.py 20021 0.25,0.5,1 3.5,4,5,6,8 > pC_20021.log 2>&1 &
nice -n 10 sage -python pC.py 50021 0.25,0.5,1 3.5,4,5,6,8 > pC_50021.log 2>&1 &
wait
echo done > runC.done
