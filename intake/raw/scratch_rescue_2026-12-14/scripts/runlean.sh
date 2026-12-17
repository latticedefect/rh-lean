#!/bin/sh
# usage: runlean.sh file...   (compiles each with lake env lean, waiting while >6 lean compiles run)
cd /Users/tomblackburn/Developer/rh-lean
for f in "$@"; do
  while [ "$(ps -axo comm=,args= | awk '$1 ~ /\/lean$/' | grep -v -- '--server' | grep -v -- '--worker' | wc -l)" -gt 6 ]; do sleep 30; done
  s=$(date +%s)
  lake env lean "$f" > "$f.out" 2>&1
  echo "rc=$? secs=$(( $(date +%s) - s ))" >> "$f.out"
  echo "$f: $(tail -1 "$f.out") errors=$(grep -c 'error' "$f.out")"
done
