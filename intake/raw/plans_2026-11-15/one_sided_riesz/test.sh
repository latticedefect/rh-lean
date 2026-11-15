#!/bin/sh
# Compiles a file of this folder at the pin. The one outside module is Seth Schultz's Landau lemma
# (intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean,
# Mathlib only, compiled unchanged), built once into .lake/intake_build_riesz/ together with this folder's own modules.
# Usage (repository root): sh intake/raw/plans_2026-11-15/one_sided_riesz/test.sh <Module>   (saves <Module>.out)
#        sh intake/raw/plans_2026-11-15/one_sided_riesz/test.sh --deps                    (builds the Landau module)
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-15/one_sided_riesz
B=.lake/intake_build_riesz
mkdir -p $B
if [ "$1" = "--deps" ]; then
  lake env lean -o $B/NonnegativeMellinBoundary.olean -i $B/NonnegativeMellinBoundary.ilean \
    intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean
  exit 0
fi
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$B lean -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
# OneSidedWire.lean also imports the intake module FoldStep: compile it against .lake/intake_build instead
# (after `/usr/bin/python3 scripts/intake_graph.py build`): lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean $D/OneSidedWire.lean"
