#!/bin/sh
# Compiles a file of this folder at the pin as a module into .lake/intake_build_stacks/ (gitignored), with that folder and
# the prebuilt intake modules of .lake/intake_build/ (built by `/usr/bin/python3 scripts/intake_graph.py build`) on the
# search path, saving Lean's output beside it as <file>.out.
# Usage (repository root), in this order: sh intake/raw/plans_2026-11-12/weil_eichler_stacks/test.sh ZetaCounts, then
#   WireStacks (which imports the intake module StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PositiveExponentialSums).
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/weil_eichler_stacks
O=.lake/intake_build_stacks
mkdir -p $O
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O:$PWD/.lake/intake_build lean --root=$D -o $O/$1.olean -i $O/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
