#!/bin/sh
# Compiles a file of this folder at the pin as module <file> (root: this folder) into .lake/intake_build_p2/ (olean, ilean),
# against Mathlib, the repository's sealed modules and the oleans already in .lake/intake_build_p2/ (build_sp.sh, earlier
# build.sh runs), saving Lean's output beside it as <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-12/p2_theta/build.sh ThetaLeeYang
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/p2_theta
B=$PWD/.lake/intake_build_p2
mkdir -p $B
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$B lean --root=$D -o $B/$1.olean -i $B/$1.ilean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
