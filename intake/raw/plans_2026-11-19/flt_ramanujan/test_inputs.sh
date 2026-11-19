#!/bin/sh
# Compiles one file of this folder (a door on named FLT hypotheses) at the pin with `lake env lean -M 30000`, against this
# folder's modules in .lake/intake_build_fltram/ (RamanujanFromWeil by test.sh, FLTDefs/FLTWidthInputs by build_inputs.sh),
# the sibling folder plans_2026-11-16/brandt_ramanujan's modules in .lake/intake_build_bram/ (its build.sh: RamanujanOfToric,
# FLTInputs.*, BrandtRamanujanFLT) and LatticeClasses in .lake/intake_build_ymnewer/. Output: <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-19/flt_ramanujan/test_inputs.sh <Module>
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-19/flt_ramanujan
B=.lake/intake_build_fltram
mkdir -p $B
lake env sh -c "LEAN_PATH=$PWD/$B:$PWD/.lake/intake_build_bram:\$LEAN_PATH:$PWD/.lake/intake_build_ymnewer lean -M 30000 --root=$D -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
