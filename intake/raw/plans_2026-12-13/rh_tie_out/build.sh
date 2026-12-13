#!/bin/sh
# rh_tie_out: every statement the record proves equivalent to RH (or GRH), derived from RH (or GRH) in Lean.
# - TieOutMeta.lean (the closure, the door and clash reading) compiled into .lake/rh_tie_out_scratch/;
# - gen_drivers.py writes TieOutBuilt.lean (imports the 562 built modules of built_modules.txt) from dag/routes.jsonl;
# - those modules built with lake (`lake build <modules>`), then TieOutBuilt compiled as a module: its RH.TieOut.* theorems
#   are kernel-checked and importable; it writes built.jsonl;
# - run_intake.py: each compiled intake module with an equivalence, door, open statement or negation, on top of TieOutBuilt;
#   writes intake/<module>.jsonl and intake/NOT_READ.txt;
# - render.py writes TIE_OUT.md.
# Usage (repository root): sh intake/raw/plans_2026-12-13/rh_tie_out/build.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-13/rh_tie_out
O=.lake/rh_tie_out_scratch
mkdir -p $O
lake env lean -o $O/TieOutMeta.olean -i $O/TieOutMeta.ilean $D/TieOutMeta.lean
python3 -I $D/gen_drivers.py
lake build $(cat $D/built_modules.txt)
t0=$(date +%s)
lake env sh -c "LEAN_PATH=$PWD/$O:\$LEAN_PATH lean -o $O/TieOutBuilt.olean -i $O/TieOutBuilt.ilean $D/TieOutBuilt.lean" > $D/TieOutBuilt.out 2>&1 || { cat $D/TieOutBuilt.out; exit 1; }
echo "== TieOutBuilt: $(( $(date +%s) - t0 )) s"
python3 -I $D/run_intake.py
python3 -I $D/render.py
