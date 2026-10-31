#!/bin/sh
# cand_sos: the registered runs, 5 in parallel. From the repository root: sh compute/sage/cand_sos/run_all.sh
R=compute/receipts/2026-10-30_cand_sos/data
run() { sage -python compute/sage/cand_sos/cand_sos.py "$1" "$2" "$3" "$R/$1_a$2_J$3.json" >> "$R/run.log" 2>&1; }
date > "$R/run.log"
run Z 0.5476366937 20 &
run Z 0.5476366937 56 &
run Z 1.0 20 &
run Z 1.0 70 &
run Z 1.5 20 &
wait
run Z 1.5 85 &
run Z 2.0 100 &
run DH 2.0 100 &
run DH 2.0 20 &
run DH 1.5 85 &
wait
date >> "$R/run.log"
