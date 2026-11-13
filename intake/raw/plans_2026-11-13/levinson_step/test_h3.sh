#!/bin/sh
# Compiles a file of this folder at the pin against the intake modules in .lake/intake_build/ and the level-2 odd bound's modules
# in .lake/intake_build_h3/ (built by plans_2026-11-12/door_h3_level_two/test.sh), saving Lean's output beside it as <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-13/levinson_step/test_h3.sh OddSectorTwo
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-13/levinson_step
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/.lake/intake_build_h3 lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
