#!/bin/sh
# Compiles one file of this folder at the pin with `lake env lean` (no `lake build`), saving Lean's output beside it as
# <file>.out and the module into .lake/intake_build_fltram/ (gitignored). `LatticeClasses` comes from
# .lake/intake_build_ymnewer/ (built by plans_2026-11-17/ym_gap_newer/test.sh WalkEntropy, then LatticeClasses).
# Usage (repository root): sh intake/raw/plans_2026-11-19/flt_ramanujan/test.sh RamanujanFromWeil
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-19/flt_ramanujan
B=.lake/intake_build_fltram
mkdir -p $B
lake env sh -c "LEAN_PATH=$PWD/$B:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean --root=$D -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
