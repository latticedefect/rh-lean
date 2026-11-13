#!/bin/sh
# Compiles a file of this folder at the pin against the intake modules in .lake/intake_build/ (built by
# `/usr/bin/python3 scripts/intake_graph.py build`) and this folder's own modules in .lake/intake_build_h3/, writing the
# file's .olean/.ilean to .lake/intake_build_h3/ (so a later file can import it) and Lean's output beside it as <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-12/door_h3_level_two/test.sh Parity
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/door_h3_level_two
O=.lake/intake_build_h3
mkdir -p $O
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/$O lean --root=$D -o $O/$1.olean -i $O/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
