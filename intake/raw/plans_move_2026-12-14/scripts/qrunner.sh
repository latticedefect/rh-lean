#!/bin/sh
W=/private/tmp/claude-501/s/824713970963/scratchpad/intake/work
cd /Users/tomblackburn/Developer/rh-lean
while true; do
  f=$(ls $W/queue/*.txt 2>/dev/null | head -1)
  if [ -z "$f" ]; then sleep 10; continue; fi
  n=$(basename $f .txt)
  MAXB=4 LIMIT=6 /usr/bin/python3 $W/buildchain.py $(cat $f | tr '\n' ' ') > $W/q_$n.log 2>&1
  mv $f $f.done
done
