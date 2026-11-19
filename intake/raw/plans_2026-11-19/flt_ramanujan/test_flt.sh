#!/bin/sh
# Compiles one file of this folder against the FLT statements laid out by scratch/layout.py (stmt mode) and built by
# scratch/build.py into .lake/fltram_build/ (gitignored), and against this folder's RamanujanFromWeil. Output: <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-19/flt_ramanujan/test_flt.sh <Module>
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-19/flt_ramanujan
B=.lake/intake_build_fltram
mkdir -p $B
lake env sh -c "LEAN_PATH=$PWD/$B:$PWD/.lake/fltram_build:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean --root=$D -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
