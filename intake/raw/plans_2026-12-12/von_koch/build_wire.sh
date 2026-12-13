#!/bin/sh
# Compiles FFLefschetz, FFFrobenius, FFCurves, FFWire and FFAllCurves into .lake/von_koch_scratch/ (after build_ff.sh made FFVonKoch, and
# build_par.py made the record's curve and Bombieri modules: see NOTES.md), then WireAxioms.lean prints the axioms.
# Output: FFLefschetz.out, FFFrobenius.out, FFCurves.out, FFWire.out, FFAllCurves.out, WireAxioms.out.
# Usage (repository root): sh intake/raw/plans_2026-12-12/von_koch/build_wire.sh
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-12-12/von_koch
O=.lake/von_koch_scratch
LP="$PWD/$O:\$LEAN_PATH"
for m in FFLefschetz FFFrobenius FFCurves FFWire FFAllCurves; do
  t0=$(date +%s)
  lake env sh -c "LEAN_PATH=$LP lean --root=$D -o $O/$m.olean -i $O/$m.ilean $D/$m.lean" > $D/$m.out 2>&1 \
    || { cat $D/$m.out; exit 1; }
  echo "== $m: $(( $(date +%s) - t0 )) s"
done
lake env sh -c "LEAN_PATH=$LP lean $D/WireAxioms.lean" > $D/WireAxioms.out 2>&1 || { cat $D/WireAxioms.out; exit 1; }
cat $D/FFLefschetz.out $D/FFFrobenius.out $D/FFCurves.out $D/FFWire.out $D/FFAllCurves.out $D/WireAxioms.out
