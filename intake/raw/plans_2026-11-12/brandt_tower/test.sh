#!/bin/sh
# Compiles a file of this folder at the pin against the modules in .lake/intake_build_btower/ (built by build.sh),
# saving Lean's output beside it as <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-12/brandt_tower/test.sh CertTowerGap
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-12/brandt_tower
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build_btower lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
