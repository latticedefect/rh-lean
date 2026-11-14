#!/bin/sh
# Compiles a file of this folder at the pin against the intake modules in .lake/intake_build/ and the thesis modules in
# .lake/intake_thesis/ (built by plans_2026-11-12/thesis_unit11_layout/build.sh), saving Lean's output beside it as <file>.out.
# Usage (repository root): sh intake/raw/plans_2026-11-13/levinson_step/test_thesis.sh LevinsonEquiv
set -e
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-13/levinson_step
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build:$PWD/.lake/intake_thesis lean $D/$1.lean" > $D/$1.out 2>&1 || { cat $D/$1.out; exit 1; }
cat $D/$1.out
