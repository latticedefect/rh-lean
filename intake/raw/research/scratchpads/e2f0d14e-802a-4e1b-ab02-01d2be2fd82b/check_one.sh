#!/bin/bash
# usage: check_one.sh <file>   (run from openai-math/lean; needs BLOGS)
f="$1"; log="$BLOGS/$(echo "$f" | tr '/' '_').log"
LEAN_NUM_THREADS=1 timeout 900 lake env lean "$f" > "$log" 2>&1
code=$?
grep -v 'local changes' "$log" > "$log.tmp"; mv "$log.tmp" "$log"
n=$(grep -c ': error' "$log")
echo "$code $n $f" >> "$BLOGS/_summary.txt"
