#!/bin/sh
# Compiles a file of this folder at the pin, against the intake modules of .lake/intake_build/ (built by
# `/usr/bin/python3 scripts/intake_graph.py build`), into .lake/intake_build_qi/. `ChiL` is Mathlib only; `QiDoor` imports
# it and the intake modules `KFarPairing` and `OneSidedZ` (plans_2026-11-15/one_sided_riesz/).
# Usage (repository root): sh intake/raw/plans_2026-11-16/qi_criterion/test.sh <Module>   (saves <Module>.out)
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-16/qi_criterion
B=.lake/intake_build_qi
mkdir -p $B
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/$B lean -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
