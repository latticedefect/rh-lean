#!/bin/bash
# run_september_set.sh (2026-09-05): send-day dry run of notebooks 58–107 from THIS folder; outputs go to ./_out/;
# then diff each _out/NN_*.txt against the receipts in ../../../11_qm_brandt_arithmetic/sage/_out/ (timing lines ignored).
cd "$(dirname "$0")"
LOG=_out/_runlog_2026-09-05.txt; : > "$LOG"
SRC=../../../11_qm_brandt_arithmetic/sage/_out
for f in 58_*.sage 63_*.sage 65_*.sage 66_*.sage 67_*.sage 68_*.sage 69_*.sage 8[0-9]_*.sage 9[0-4]_*.sage 96_*.sage 97_*.sage 98_*.sage 99_*.sage 10[0-3]_*.sage 104_*.sage 105_*.sage 106_*.sage 107_*.sage; do
  [ -f "$f" ] || continue
  if [[ "$f" == 104_* ]]; then
    for g in 104a_*.gp 104b_*.gp; do echo "== $g $(date +%T)" >> "$LOG"; timeout 2400 sage -gp -q < "$g" > "_out/${g%.gp}.rerun.txt" 2>&1; echo "   exit $?" >> "$LOG"; done
  fi
  echo "== $f $(date +%T)" >> "$LOG"
  timeout 2400 sage "$f" > "_out/${f%.sage}.rerun.stdout" 2>&1; echo "   exit $?" >> "$LOG"
done
echo "== 95_merged_seam_table.py $(date +%T)" >> "$LOG"; python3 95_merged_seam_table.py > _out/95.rerun.stdout 2>&1; echo "   exit $?" >> "$LOG"
echo "== diffs vs $SRC (timing/date lines ignored)" >> "$LOG"
for t in _out/*.txt; do b=$(basename "$t"); case "$b" in _runlog*|*rerun*|85_lmfdb*|93_run.log|94_run.log) continue;; esac
  if [ -f "$SRC/$b" ]; then
    if diff <(grep -v -E '\[[0-9]+s\]|\([0-9.]+s\)|[0-9]{2}:[0-9]{2}:[0-9]{2}|^\s*$' "$t") <(grep -v -E '\[[0-9]+s\]|\([0-9.]+s\)|[0-9]{2}:[0-9]{2}:[0-9]{2}|^\s*$' "$SRC/$b") > /dev/null; then echo "   same   $b" >> "$LOG"; else echo "   DIFF   $b" >> "$LOG"; fi
  else echo "   noref  $b" >> "$LOG"; fi
done
echo "== done $(date +%T)" >> "$LOG"
